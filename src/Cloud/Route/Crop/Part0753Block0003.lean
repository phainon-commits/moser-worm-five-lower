import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P753L403S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [5,1737534682450688,5,0,11,2,9,1,0,30057400317099008,6,9,1,4,0,11,2,2,2,5,1,1,0,1,0,0,17685232712067584,6,11,2,9,3,10,0,2,0,4,1,1,2,1,0,0,1525708058449152,7,11,2,12,9,1,10,0,2,0,3,1,1,2,1,0,0,21051718267861504,7,12,9,3,10,0,11,2,2,3,5,1,1,0,1,0,2,2,5,1,1,9,1,0,0] [0],.corner [3,26187373143681792,6,9,1,4,0,11,2,0,22782019343022080,6,11,2,9,3,10,0,0,23088201551224064,7,11,2,12,9,3,10,0,0] [0],.corner [3,26187373143681536,6,9,1,4,0,11,2,0,22782019343022080,6,11,2,9,3,10,0,0,23088201551224320,7,11,2,12,9,3,10,0,0] [0]],[0,0,0,0,0,1,0,-8,2719696793371278,-1,73100456770960552,0,-3,221069929750888758,0,-3,222838489188895868,-9,-9149062643003164,-1,70742377520284405,-9,-9687242798473938,-9,-10763603109415486,0,-8,5439393586742556,0,0,0,0,0,2,0,-8,2719696793371278,-1,73100456770960552,0,-3,221069929750888758,0,-3,222838489188895868,-9,-9149062643003164,-1,70742377520284405,-9,-9687242798473938,-9,-10763603109415486,0,-8,5439393586742556,-2,318340698841279812]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L403S4O0
namespace FifthStrict.CloudRoute.Crop.P753L403S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,2,12,9,1,5,2,0,3,1,1,11,1,0,0] [0],.land 753 403 9 0],[0,1,-5,-13750071887721951]⟩
def localLedger : Ledger := fun key => if key = (753,403,9,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S9O0
namespace FifthStrict.CloudRoute.Crop.P753L403S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,12,1,0] [0],.land 753 403 10 0],[0,1,-5,-13750071887721951]⟩
def localLedger : Ledger := fun key => if key = (753,403,10,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S10O0
namespace FifthStrict.CloudRoute.Crop.P753L403S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,11,2,12,9,3,1,5,2,1,6,1,1,2,1,2,0,2,1,1,2,1,0,0,0] [0],.land 753 403 11 0],[0,1,-5,-14444875709017625]⟩
def localLedger : Ledger := fun key => if key = (753,403,11,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S11O0
namespace FifthStrict.CloudRoute.Crop.P753L403S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,12,1,0] [0],.land 753 403 12 0],[0,1,-5,-14444875709017625]⟩
def localLedger : Ledger := fun key => if key = (753,403,12,0) then some [(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S12O0
namespace FifthStrict.CloudRoute.Crop.P753L403S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,12,1,0] [0],.land 753 403 13 0],[0,1,-5,-13750071887721951]⟩
def localLedger : Ledger := fun key => if key = (753,403,13,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13750071887721951,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S13O0
namespace FifthStrict.CloudRoute.Crop.P753L403S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,9,1,0] [0],.land 753 403 14 0],[0,1,-5,-13619768699271285]⟩
def localLedger : Ledger := fun key => if key = (753,403,14,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13619768699271285,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S14O0
namespace FifthStrict.CloudRoute.Crop.P753L403S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,12,1,0] [0],.land 753 403 15 0],[0,1,-5,-14444875709017625]⟩
def localLedger : Ledger := fun key => if key = (753,403,15,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S15O0
namespace FifthStrict.CloudRoute.Crop.P753L403S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,9,1,0] [0],.land 753 403 16 0],[0,1,-5,-14444875709017625]⟩
def localLedger : Ledger := fun key => if key = (753,403,16,0) then some [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-14444875709017625,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P753L403S16O0
namespace FifthStrict.CloudRoute.Crop.P753L403S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,2,12,9,3,5,2,0,3,1,1,11,1,0,0] [6,10,0,2,0,9,0,0,0],.corner [5,1737534682450688,5,0,11,2,9,1,0,30057400317099008,6,9,1,4,0,11,2,2,2,5,1,1,0,1,0,0,17685232712067584,6,11,2,9,3,10,0,2,0,4,1,1,2,1,0,0,1525708058449152,7,11,2,12,9,1,10,0,2,0,3,1,1,2,1,0,0,21051718267861504,7,12,9,3,10,0,11,2,2,3,5,1,1,0,1,0,2,2,5,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,0,11,2,7,12,9,3,5,2,1,5,1,1,2,1,0,0] [6,2,0,12,0,0,0]],[0,1,1,2,-9,-9687242798473938,-9,-10763603109415486,1,-8,5439393586742556,-2,332489174345336692]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L403S20O0
namespace FifthStrict.CloudRoute.Crop.P753L422S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,12,9,1,5,10,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,8,0,6,2,7,12,9,1,5,2,0,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,6,0,6,2,12,1,5,1,3,0] [2,0,0]],[0,1,-3,222838489188895868,2,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L422S0O0
namespace FifthStrict.CloudRoute.Crop.P753L422S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,7,12,9,1,5,4,10,2,1,6,1,1,7,1,2,2,5,1,1,9,1,0,0,0] [0],.corner [1,72057594037927936,8,0,2,7,12,9,1,5,10,2,2,6,1,1,12,1,0,0] [0],.land 753 422 1 0,.corner [1,72057594037927936,8,0,2,7,12,9,1,5,4,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,3,-8,5317967893877364,-5,-11488489535070114,-4,5559965397118400]⟩
def localLedger : Ledger := fun key => if key = (753,422,1,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5559965397118400,10878787173485113),(-11488489535070114,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5317967893877364),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L422S1O0
namespace FifthStrict.CloudRoute.Crop.P753L422S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,12,1,5,0] [0],.land 753 422 2 0],[0,1,-5,-11428045463463279]⟩
def localLedger : Ledger := fun key => if key = (753,422,2,0) then some [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-11428045463463279,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L422S2O0
namespace FifthStrict.CloudRoute.Crop.P753L426S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,12,9,1,4,0] [0],.corner [1,72057594037927936,7,0,6,7,12,9,1,4,0] [2,9,5,0,0,0,0],.corner [1,72057594037927936,8,0,11,6,7,12,9,1,4,1,7,0] [2,10,0,5,0,9,4,0,6,0,0,0,0]],[0,1,2,-3,222838489188895868,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L426S0O0
namespace FifthStrict.CloudRoute.Crop.P753L426S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,12,9,1,4,0] [0],.corner [1,72057594037927936,7,0,6,7,12,9,1,4,0] [2,9,5,0,0,0,0],.corner [1,72057594037927936,8,0,11,6,7,12,9,1,4,1,7,0] [2,10,0,5,0,9,4,0,6,0,0,0,0]],[0,1,2,-3,222838489188895868,-1,61310060517579817]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L426S1O0
namespace FifthStrict.CloudRoute.Crop.P753L426S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 753 426 3 0,.corner [1,72057594037927936,9,0,6,7,12,9,1,3,4,10,2,2,7,1,1,12,1,2,1,4,1,1,9,1,0,0,0] [0]],[0,1,-5,-4625614030778978]⟩
def localLedger : Ledger := fun key => if key = (753,426,3,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4625614030778978),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P753L426S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0753Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P753L403S4O0.localLedger,P753L403S4O0.packet,P753L403S4O0.box),(P753L403S9O0.localLedger,P753L403S9O0.packet,P753L403S9O0.box),(P753L403S10O0.localLedger,P753L403S10O0.packet,P753L403S10O0.box),(P753L403S11O0.localLedger,P753L403S11O0.packet,P753L403S11O0.box),(P753L403S12O0.localLedger,P753L403S12O0.packet,P753L403S12O0.box),(P753L403S13O0.localLedger,P753L403S13O0.packet,P753L403S13O0.box),(P753L403S14O0.localLedger,P753L403S14O0.packet,P753L403S14O0.box),(P753L403S15O0.localLedger,P753L403S15O0.packet,P753L403S15O0.box),(P753L403S16O0.localLedger,P753L403S16O0.packet,P753L403S16O0.box),(P753L403S20O0.localLedger,P753L403S20O0.packet,P753L403S20O0.box),(P753L422S0O0.localLedger,P753L422S0O0.packet,P753L422S0O0.box),(P753L422S1O0.localLedger,P753L422S1O0.packet,P753L422S1O0.box),(P753L422S2O0.localLedger,P753L422S2O0.packet,P753L422S2O0.box),(P753L426S0O0.localLedger,P753L426S0O0.packet,P753L426S0O0.box),(P753L426S1O0.localLedger,P753L426S1O0.packet,P753L426S1O0.box),(P753L426S3O0.localLedger,P753L426S3O0.packet,P753L426S3O0.box)]
private theorem batchOK_Part0753Block0003 : CropRoute.batchPackets batchRows_Part0753Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P753L403S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S4O0
namespace FifthStrict.CloudRoute.Crop.P753L403S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S9O0
namespace FifthStrict.CloudRoute.Crop.P753L403S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S10O0
namespace FifthStrict.CloudRoute.Crop.P753L403S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S11O0
namespace FifthStrict.CloudRoute.Crop.P753L403S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S12O0
namespace FifthStrict.CloudRoute.Crop.P753L403S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S13O0
namespace FifthStrict.CloudRoute.Crop.P753L403S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S14O0
namespace FifthStrict.CloudRoute.Crop.P753L403S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S15O0
namespace FifthStrict.CloudRoute.Crop.P753L403S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S16O0
namespace FifthStrict.CloudRoute.Crop.P753L403S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L403S20O0
namespace FifthStrict.CloudRoute.Crop.P753L422S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L422S0O0
namespace FifthStrict.CloudRoute.Crop.P753L422S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L422S1O0
namespace FifthStrict.CloudRoute.Crop.P753L422S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L422S2O0
namespace FifthStrict.CloudRoute.Crop.P753L426S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L426S0O0
namespace FifthStrict.CloudRoute.Crop.P753L426S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L426S1O0
namespace FifthStrict.CloudRoute.Crop.P753L426S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L426S3O0
