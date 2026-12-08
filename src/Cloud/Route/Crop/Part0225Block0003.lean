import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P225L284S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,9,3,1,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,7,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L284S2O0
namespace FifthStrict.CloudRoute.Crop.P225L284S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,10,11,0,12,9,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,1,4,0] [0],.corner [1,72057594037927936,5,0,12,9,1,10,0] [0],.corner [1,72057594037927936,8,0,5,12,9,1,3,4,10,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,9,1,7,4,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,5,12,9,1,3,4,10,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,9,0,2,5,12,9,1,7,4,10,2,0,4,1,1,2,1,0,2,0,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,9,0,5,12,9,1,3,4,10,11,2,1,6,1,1,12,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,10,0,2,5,12,9,1,7,4,10,11,2,0,5,1,1,2,1,2,0,4,1,1,2,1,0,0,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,9,0,5,12,9,1,3,4,10,11,2,0,4,1,1,5,1,0,2,0,3,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,0,5,12,9,1,4,10,2,0,3,1,1,5,1,0,0] [2,5,0,4,0,6,0,8,0,1,0,0,0],.corner [1,72057594037927936,5,0,5,9,1,10,0] [0],.corner [1,72057594037927936,6,0,11,12,9,3,4,1,4,0] [0],.corner [1,72057594037927936,6,0,12,9,3,4,10,1,1,0] [0],.corner [1,72057594037927936,6,0,12,9,3,4,10,1,1,0] [2,1,0,0,0],.corner [1,72057594037927936,8,0,5,12,9,3,4,10,11,1,1,0] [0],.corner [1,72057594037927936,8,0,5,12,9,3,4,10,11,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,9,0,5,12,9,3,7,4,10,11,2,0,4,1,1,5,1,0,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,5,12,9,3,4,10,0] [0],.corner [1,72057594037927936,7,0,5,12,9,3,4,10,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,5,12,9,3,7,4,10,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,5,12,9,3,4,10,2,0,3,1,1,5,1,0,0] [2,1,0,0,0],.corner [1,72057594037927936,7,0,5,12,9,3,4,10,2,0,3,1,1,5,1,0,0] [2,0,0],.corner [1,72057594037927936,8,0,5,12,9,3,4,10,11,0] [0],.corner [1,72057594037927936,8,0,5,12,9,3,7,10,11,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,5,9,3,4,10,11,0] [2,1,6,0,5,0,0,0,0],.corner [1,72057594037927936,8,0,5,12,9,3,4,10,11,2,0,4,1,1,5,1,0,0] [2,5,0,1,6,0,0,0,0],.corner [1,72057594037927936,7,0,11,12,9,1,3,4,2,2,6,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,0,5,12,9,1,3,4,10,2,2,6,1,1,9,1,0,0] [2,5,0,6,0,4,0,0,0],.corner [1,72057594037927936,8,0,2,12,9,1,3,7,10,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,9,0,2,5,12,9,1,3,7,10,2,0,4,1,1,2,1,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,10,0,2,5,12,9,1,3,7,10,11,2,4,9,1,1,1,1,2,0,3,1,1,1,1,0,0,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,12,1,10,0] [0],.corner [1,72057594037927936,7,0,5,12,9,3,7,10,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,0,5,2,9,3,7,10,11,2,0,4,1,1,5,1,0,0] [0]],[0,0,0,1,2,3,4,5,-5,-4305441243766195,2,-8,-4759469388399738,6,5,-5,-4305441243766195,6,5,-5,-4305441243766195,-8,-4759469388399738,-9,-11301783264886261,-6,5439393586742556,2,-8,-4079545190056918,2,-8,-2719696793371279,-9,-11839963420357035,7,8,9,-5,-4305441243766195,8,9,-5,-4305441243766195,-8,-4759469388399738,-6,5439393586742556,3,6,5,-5,-4305441243766195,10,-8,-3399620991714099,-6,5439393586742556,-8,-4079545190056918,2,-8,-2719696793371279,7,8,9,-5,-4305441243766195,11,-8,-4759469388399738,11,-9,-9149062643003164,-6,5439393586742556,11,-8,-4079545190056918,11,-8,-2719696793371279,-9,-9687242798473938,-9,-10763603109415486,-9,-12916323731298583,12,13,-9,-15069044353181680,14,15,0,16,17,-1,61310060517579817,-3,197194377337792771,16,-5,-4305441243766195,0,16,17,-1,61310060517579817,-3,197194377337792771,16,-5,-4305441243766195,-8,-4759469388399738,-6,5439393586742556,18,0,19,20,-1,61310060517579817,-3,197194377337792771,19,-5,-4305441243766195,21,-8,-3399620991714099,-6,5439393586742556,-8,-4079545190056918,22,-8,-2719696793371279,23,16,24,-1,61310060517579817,16,-5,-4305441243766195,16,24,-1,61310060517579817,16,-5,-4305441243766195,-8,-4759469388399738,16,24,-1,61310060517579817,16,-5,-4305441243766195,25,-8,-4759469388399738,-9,-9149062643003164,-6,5439393586742556,26,-8,-4079545190056918,18,-8,-2719696793371279,-9,-9687242798473938,-9,-10763603109415486,-9,-12916323731298583,-4,16318180760227669,-3,196310097618789216,-3,194541538180782106,-3,191004419304767886,0,0,0,27,2,-9,-15069044353181680,2,28,29,5,-5,-4305441243766195,2,-8,-4759469388399738,30,5,-5,-4305441243766195,30,5,-5,-4305441243766195,-8,-4759469388399738,-9,-11301783264886261,-6,5439393586742556,2,-8,-4079545190056918,2,-8,-2719696793371279,-9,-11839963420357035,11,31,9,-5,-4305441243766195,31,9,-5,-4305441243766195,-8,-4759469388399738,-6,5439393586742556,3,30,5,-5,-4305441243766195,30,5,-5,-4305441243766195,-8,-3399620991714099,-6,5439393586742556,-8,-4079545190056918,2,-8,-2719696793371279,32,31,9,-5,-4305441243766195,11,-8,-4759469388399738,11,-9,-9149062643003164,-6,5439393586742556,11,-8,-4079545190056918,11,-8,-2719696793371279,-9,-9687242798473938,-9,-10763603109415486,-9,-12916323731298583,27,2,-9,-15069044353181680,2,3,33,5,-5,-4305441243766195,2,-8,-4759469388399738,33,5,-5,-4305441243766195,33,5,-5,-4305441243766195,-8,-4759469388399738,-9,-11301783264886261,-6,5439393586742556,2,-8,-4079545190056918,2,-8,-2719696793371279,-9,-11839963420357035,7,34,9,-5,-4305441243766195,24,9,-5,-4305441243766195,-8,-4759469388399738,-6,5439393586742556,3,33,5,-5,-4305441243766195,33,5,-5,-4305441243766195,-8,-3399620991714099,-6,5439393586742556,-8,-4079545190056918,2,-8,-2719696793371279,7,34,9,-5,-4305441243766195,11,-8,-4759469388399738,11,-9,-9149062643003164,-6,5439393586742556,11,-8,-4079545190056918,11,-8,-2719696793371279,-9,-9687242798473938,-9,-10763603109415486,-9,-12916323731298583,-4,16318180760227669,-3,196310097618789216,-3,194541538180782106,-3,191004419304767886,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L284S4O0
namespace FifthStrict.CloudRoute.Crop.P225L284S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,7,0] [0],.corner [1,72057594037927936,4,0,2,1,7,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L284S5O0
namespace FifthStrict.CloudRoute.Crop.P225L284S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,12,9,3,1,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,7,0] [0]],[0,1,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L284S6O0
namespace FifthStrict.CloudRoute.Crop.P225L284S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,10,11,0,12,9,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,0,12,9,1,7,0] [0],.corner [1,72057594037927936,5,0,5,1,7,10,0] [0],.corner [1,72057594037927936,5,0,12,9,3,4,0] [2,10,0,1,0,0,0],.corner [1,72057594037927936,6,0,12,9,3,4,10,1,1,0] [2,1,0,0,0],.corner [1,72057594037927936,7,0,2,5,9,3,4,10,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,12,9,1,3,7,10,2,1,5,1,1,9,1,0,0] [12,0,0]],[0,0,0,1,2,-9,-12916323731298583,3,4,5,-9,-10763603109415486,-9,-12916323731298583,-4,16318180760227669,-3,196310097618789216,-3,194541538180782106,-3,191004419304767886,6,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L284S7O0
namespace FifthStrict.CloudRoute.Crop.P225L294S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,11,5,1,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,11,5,1,3,4,10,1,1,0] [0],.corner [1,72057594037927936,8,11,8,5,9,1,3,4,10,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,8,11,8,2,5,1,3,4,10,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,11,8,5,1,3,4,10,2,1,4,1,1,5,1,0,0] [2,9,0,5,0,10,6,0,1,0,0,0,0],.corner [1,72057594037927936,5,11,5,1,3,10,0] [2,9,0,10,4,6,0,1,0,0,0,0,0]],[0,1,2,3,4,-6,2719696793371278,-8,-8159090380113836,5,-4,8159090380113834,-2,82238013867330617,-3,208690013684838987,6,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L294S0O0
namespace FifthStrict.CloudRoute.Crop.P225L308S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,11,2,12,9,3,1,7,2,1,5,1,1,2,1,0,0] [0],.land 225 308 0 0],[0,1,-5,-11831730840238201]⟩
def localLedger : Ledger := fun key => if key = (225,308,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-11831730840238201,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-17221764975064777,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P225L308S0O0
namespace FifthStrict.CloudRoute.Crop.P225L314S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,3,1,7,10,2,0,2,1,1,2,1,0,2,0,3,1,1,3,1,0,0] [0],.land 225 314 0 0,.corner [1,72057594037927936,5,0,2,3,7,10,0] [0]],[0,1,2,-9,-6277022044604867,-5,-10111128801161452]⟩
def localLedger : Ledger := fun key => if key = (225,314,0,0) then some [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-10111128801161452,-8610882487532389),(10878787173485113,13598483966856391),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6277022044604867)] else (none)
end FifthStrict.CloudRoute.Crop.P225L314S0O0
namespace FifthStrict.CloudRoute.Crop.P225L314S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,11,2,3,1,7,10,2,2,5,1,1,3,1,0,0] [0],.land 225 314 1 0],[0,1,-5,-12274005940924195]⟩
def localLedger : Ledger := fun key => if key = (225,314,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12274005940924195,-8610882487532389),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P225L314S1O0
namespace FifthStrict.CloudRoute.Crop.P225L314S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,2,1,10,0] [0],.land 225 314 2 0],[0,1,-5,-12754421126134465]⟩
def localLedger : Ledger := fun key => if key = (225,314,2,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12754421126134465,-8610882487532389),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P225L314S2O0
namespace FifthStrict.CloudRoute.Crop.P225L319S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,12,5,9,3,7,4,0,2,0,4,1,1,12,1,0,0] [0],.land 225 319 0 0],[0,1,-9,-15477033730048488]⟩
def localLedger : Ledger := fun key => if key = (225,319,0,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-15477033730048488,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P225L319S0O0
namespace FifthStrict.CloudRoute.Crop.P225L319S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,12,5,9,3,7,4,0,2,0,4,1,1,12,1,0,0] [0],.land 225 319 1 0],[0,1,-9,-15980564270850184]⟩
def localLedger : Ledger := fun key => if key = (225,319,1,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-15980564270850184,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P225L319S1O0
namespace FifthStrict.CloudRoute.Crop.P225L319S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,5,3,4,0,0] [0],.corner [1,72057594037927936,7,11,5,1,3,7,4,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L319S2O0
namespace FifthStrict.CloudRoute.Crop.P225L319S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,12,5,3,4,0,2,0,3,1,1,12,1,0,0] [0],.land 225 319 3 0],[0,1,-9,-16477009388430131]⟩
def localLedger : Ledger := fun key => if key = (225,319,3,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-16477009388430131,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P225L319S3O0
namespace FifthStrict.CloudRoute.Crop.P225L319S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,12,5,3,4,0,2,0,3,1,1,12,1,0,0] [0],.land 225 319 4 0],[0,1,-9,-16958531378284823]⟩
def localLedger : Ledger := fun key => if key = (225,319,4,0) then some [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-16958531378284823,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P225L319S4O0
namespace FifthStrict.CloudRoute.Crop.P225L319S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,12,5,9,3,4,0,2,0,4,1,1,12,1,0,0] [0],.land 225 319 5 0,.corner [1,72057594037927936,6,11,12,5,3,4,0,2,0,3,1,1,12,1,0,0] [0]],[0,1,-9,-15477056788478580,2,-5,-4470011421061596]⟩
def localLedger : Ledger := fun key => if key = (225,319,5,0) then some [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4470011421061596),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-15477056788478580,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P225L319S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0225Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P225L284S2O0.localLedger,P225L284S2O0.packet,P225L284S2O0.box),(P225L284S4O0.localLedger,P225L284S4O0.packet,P225L284S4O0.box),(P225L284S5O0.localLedger,P225L284S5O0.packet,P225L284S5O0.box),(P225L284S6O0.localLedger,P225L284S6O0.packet,P225L284S6O0.box),(P225L284S7O0.localLedger,P225L284S7O0.packet,P225L284S7O0.box),(P225L294S0O0.localLedger,P225L294S0O0.packet,P225L294S0O0.box),(P225L308S0O0.localLedger,P225L308S0O0.packet,P225L308S0O0.box),(P225L314S0O0.localLedger,P225L314S0O0.packet,P225L314S0O0.box),(P225L314S1O0.localLedger,P225L314S1O0.packet,P225L314S1O0.box),(P225L314S2O0.localLedger,P225L314S2O0.packet,P225L314S2O0.box),(P225L319S0O0.localLedger,P225L319S0O0.packet,P225L319S0O0.box),(P225L319S1O0.localLedger,P225L319S1O0.packet,P225L319S1O0.box),(P225L319S2O0.localLedger,P225L319S2O0.packet,P225L319S2O0.box),(P225L319S3O0.localLedger,P225L319S3O0.packet,P225L319S3O0.box),(P225L319S4O0.localLedger,P225L319S4O0.packet,P225L319S4O0.box),(P225L319S5O0.localLedger,P225L319S5O0.packet,P225L319S5O0.box)]
private theorem batchOK_Part0225Block0003 : CropRoute.batchPackets batchRows_Part0225Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P225L284S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S2O0
namespace FifthStrict.CloudRoute.Crop.P225L284S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S4O0
namespace FifthStrict.CloudRoute.Crop.P225L284S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S5O0
namespace FifthStrict.CloudRoute.Crop.P225L284S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S6O0
namespace FifthStrict.CloudRoute.Crop.P225L284S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S7O0
namespace FifthStrict.CloudRoute.Crop.P225L294S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L294S0O0
namespace FifthStrict.CloudRoute.Crop.P225L308S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L308S0O0
namespace FifthStrict.CloudRoute.Crop.P225L314S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L314S0O0
namespace FifthStrict.CloudRoute.Crop.P225L314S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L314S1O0
namespace FifthStrict.CloudRoute.Crop.P225L314S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L314S2O0
namespace FifthStrict.CloudRoute.Crop.P225L319S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L319S0O0
namespace FifthStrict.CloudRoute.Crop.P225L319S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L319S1O0
namespace FifthStrict.CloudRoute.Crop.P225L319S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L319S2O0
namespace FifthStrict.CloudRoute.Crop.P225L319S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L319S3O0
namespace FifthStrict.CloudRoute.Crop.P225L319S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L319S4O0
namespace FifthStrict.CloudRoute.Crop.P225L319S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L319S5O0
