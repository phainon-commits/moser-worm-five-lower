import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P753L547S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,11,2,7,12,9,3,1,5,2,0,5,1,1,11,1,2,1,5,1,1,2,1,0,0,0] [0],.land 753 547 0 0],[0,1,-5,-7428828097656008]⟩
def localLedger : Ledger := fun key => if key = (753,547,0,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7428828097656008,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L547S0O0
namespace FifthStrict.CloudRoute.Crop.P753L547S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,3,5,0] [0],.land 753 547 1 0],[0,1,-5,-7812720694500592]⟩
def localLedger : Ledger := fun key => if key = (753,547,1,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7812720694500592,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L547S1O0
namespace FifthStrict.CloudRoute.Crop.P753L547S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,7,12,9,3,4,1,6,0] [0],.land 753 547 5 0],[0,1,-7,-10425077253201241,0,-5,-1712074743398300]⟩
def localLedger : Ledger := fun key => if key = (753,547,5,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-1712074743398300),(10878787173485113,16318180760227669),(-10425077253201241,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L547S5O0
namespace FifthStrict.CloudRoute.Crop.P753L547S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,12,9,3,4,10,2,0,3,1,1,7,1,0,0] [2,9,12,0,0,0,0],.corner [1,72057594037927936,8,0,7,12,9,1,3,4,10,2,0,4,1,1,7,1,0,0] [2,12,0,9,6,0,5,0,10,0,0,0,0]],[0,1,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L547S6O0
namespace FifthStrict.CloudRoute.Crop.P753L547S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 753 547 7 0,.corner [1,72057594037927936,8,0,11,7,12,9,1,3,4,1,7,0] [0]],[0,1,-5,-418612827955819]⟩
def localLedger : Ledger := fun key => if key = (753,547,7,0) then some [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-418612827955819),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L547S7O0
namespace FifthStrict.CloudRoute.Crop.P753L547S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 753 547 8 0,.corner [1,72057594037927936,7,0,7,8,1,3,4,10,2,0,3,1,1,7,1,0,0] [0]],[0,1,-5,-372166664566792]⟩
def localLedger : Ledger := fun key => if key = (753,547,8,0) then some [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-372166664566792),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P753L547S8O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(213995691998860318,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,7,3,1,10,1,1,0] [0],.land 753 1172 0 0],[0,1,-7,-17030497459178322]⟩
def localLedger : Ledger := fun key => if key = (753,1172,0,0) then some [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(213995691998860318,215764251436867428),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17030497459178322,-12916323731298583),(0,1359848396685639),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1172S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 753 1172 1 0,.corner [3,53091300119611648,8,0,2,12,9,3,1,4,10,2,2,6,1,1,9,1,0,0,4723793963421952,7,0,2,12,9,1,4,10,0,14242499954894336,6,0,2,9,3,4,10,0] [0]],[0,1,-9,-5847728119484805]⟩
def localLedger : Ledger := fun key => if key = (753,1172,1,0) then some [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5847728119484805)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1172S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.land 753 1172 5 0,.corner [3,53091300119611648,8,0,2,12,9,3,1,4,10,2,2,6,1,1,9,1,0,0,4723793963421952,7,0,2,12,9,1,4,10,0,14242499954894336,6,0,2,9,3,4,10,0] [0]],[0,1,-9,-5546850915003497]⟩
def localLedger : Ledger := fun key => if key = (753,1172,5,0) then some [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5546850915003497)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1172S5O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,8,3,1,10,2,0,4,1,1,6,1,0,0] [0],.land 753 1172 6 0,.corner [3,53091300119611648,8,0,2,12,9,3,1,4,10,2,2,6,1,1,9,1,0,0,4723793963421952,7,0,2,12,9,1,4,10,0,14242499954894336,6,0,2,9,3,4,10,0] [0]],[0,1,2,-9,-5920494760248067,-7,-16138796982749951]⟩
def localLedger : Ledger := fun key => if key = (753,1172,6,0) then some [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-16138796982749951,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5920494760248067)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1172S6O0
namespace FifthStrict.CloudRoute.Crop.P753L1280S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,7,1,10,2,1,4,1,1,2,1,0,0] [0],.land 753 1280 0 0],[0,1,-7,-15658955375988223]⟩
def localLedger : Ledger := fun key => if key = (753,1280,0,0) then some [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-15658955375988223,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1280S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1280S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,12,9,1,5,10,0] [0],.corner [3,24578714839064576,7,10,0,11,2,12,9,1,0,40132149599382784,4,0,2,1,10,0,7346729599480576,5,0,2,3,1,10,0] [0],.land 753 1280 1 0,.corner [1,72057594037927936,7,0,2,12,9,1,5,10,0] [0]],[0,1,2,3,-7,-10556413026974469,-5,-11700875690617205,-4,11580109324737458]⟩
def localLedger : Ledger := fun key => if key = (753,1280,1,0) then some [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(222838489188895868,224607048626902978),(11580109324737458,16318180760227669),(-11700875690617205,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10556413026974469),(0,2719696793371278),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1280S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1280S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.land 753 1280 2 0,.corner [1,72057594037927936,7,0,2,12,9,1,5,10,0] [0]],[0,1,-7,-8768620163761114]⟩
def localLedger : Ledger := fun key => if key = (753,1280,2,0) then some [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8768620163761114),(0,2719696793371278),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1280S2O0
namespace FifthStrict.CloudRoute.Crop.P753L1290S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(10878787173485113,13598483966856391),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,10,0] [0],.corner [1,72057594037927936,8,0,6,2,7,12,9,1,10,2,0,4,1,1,6,1,0,0] [0],.land 753 1290 0 0],[0,1,2,-7,-14943689359713599,-5,-11301361727961138]⟩
def localLedger : Ledger := fun key => if key = (753,1290,0,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(10878787173485113,13598483966856391),(-11301361727961138,-10763603109415486),(5439393586742556,8159090380113834),(-14943689359713599,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1290S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1290S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,10,0] [0],.corner [1,72057594037927936,6,0,6,2,7,1,10,2,1,4,1,1,2,1,0,0] [0],.land 753 1290 1 0],[0,1,2,-7,-16298056515364758,-4,11091522087787347]⟩
def localLedger : Ledger := fun key => if key = (753,1290,1,0) then some [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(11091522087787347,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-16298056515364758,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P753L1290S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1290S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,5,10,0] [0],.corner [1,72057594037927936,8,0,2,7,12,9,1,5,10,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0]],[0,1,2,2,0,-3,223722768907899423,0,-1,73100456770960552,2,-9,-3767261088295421,-5,-11301783264886261,-4,13598483966856391,-2,328952055469322472]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P753L1290S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0753Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P753L547S0O0.localLedger,P753L547S0O0.packet,P753L547S0O0.box),(P753L547S1O0.localLedger,P753L547S1O0.packet,P753L547S1O0.box),(P753L547S5O0.localLedger,P753L547S5O0.packet,P753L547S5O0.box),(P753L547S6O0.localLedger,P753L547S6O0.packet,P753L547S6O0.box),(P753L547S7O0.localLedger,P753L547S7O0.packet,P753L547S7O0.box),(P753L547S8O0.localLedger,P753L547S8O0.packet,P753L547S8O0.box),(P753L1172S0O0.localLedger,P753L1172S0O0.packet,P753L1172S0O0.box),(P753L1172S1O0.localLedger,P753L1172S1O0.packet,P753L1172S1O0.box),(P753L1172S5O0.localLedger,P753L1172S5O0.packet,P753L1172S5O0.box),(P753L1172S6O0.localLedger,P753L1172S6O0.packet,P753L1172S6O0.box),(P753L1280S0O0.localLedger,P753L1280S0O0.packet,P753L1280S0O0.box),(P753L1280S1O0.localLedger,P753L1280S1O0.packet,P753L1280S1O0.box),(P753L1280S2O0.localLedger,P753L1280S2O0.packet,P753L1280S2O0.box),(P753L1290S0O0.localLedger,P753L1290S0O0.packet,P753L1290S0O0.box),(P753L1290S1O0.localLedger,P753L1290S1O0.packet,P753L1290S1O0.box),(P753L1290S2O0.localLedger,P753L1290S2O0.packet,P753L1290S2O0.box)]
private theorem batchOK_Part0753Block0005 : CropRoute.batchPackets batchRows_Part0753Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P753L547S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L547S0O0
namespace FifthStrict.CloudRoute.Crop.P753L547S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L547S1O0
namespace FifthStrict.CloudRoute.Crop.P753L547S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L547S5O0
namespace FifthStrict.CloudRoute.Crop.P753L547S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L547S6O0
namespace FifthStrict.CloudRoute.Crop.P753L547S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L547S7O0
namespace FifthStrict.CloudRoute.Crop.P753L547S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L547S8O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1172S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1172S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1172S5O0
namespace FifthStrict.CloudRoute.Crop.P753L1172S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1172S6O0
namespace FifthStrict.CloudRoute.Crop.P753L1280S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1280S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1280S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1280S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1280S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1280S2O0
namespace FifthStrict.CloudRoute.Crop.P753L1290S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1290S0O0
namespace FifthStrict.CloudRoute.Crop.P753L1290S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1290S1O0
namespace FifthStrict.CloudRoute.Crop.P753L1290S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0753Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0753Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P753L1290S2O0
