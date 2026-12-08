import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P816L1312S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-8341792409797002),(0,1359848396685639),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,4,0,6,2,7,0] [0],.land 816 1312 0 0,.corner [1,72057594037927936,7,0,2,7,10,1,11,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,10,1,12,0] [0]],[0,1,2,-9,-816508377049793,3,-6,1307991608704290,-4,-1273362890737483]⟩
def localLedger : Ledger := fun key => if key = (816,1312,0,0) then some [(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1273362890737483,0),(-8610882487532389,-8341792409797002),(0,1307991608704290),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-816508377049793)] else (none)
end FifthStrict.CloudRoute.Crop.P816L1312S0O0
namespace FifthStrict.CloudRoute.Crop.P816L1312S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-8341792409797002),(0,1359848396685639),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,4,0,6,2,7,0] [0],.land 816 1312 1 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,3,0] [0],.corner [1,72057594037927936,6,0,2,7,1,5,12,0] [0]],[0,1,2,-9,-863510825064793,3,0,-2,341331971535372243,-6,1111919292447386,-4,-1078188412102291]⟩
def localLedger : Ledger := fun key => if key = (816,1312,1,0) then some [(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1078188412102291,0),(-8610882487532389,-8341792409797002),(0,1111919292447386),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,-863510825064793)] else (none)
end FifthStrict.CloudRoute.Crop.P816L1312S1O0
namespace FifthStrict.CloudRoute.Crop.P816L1312S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,36239570199681280,6,1,4,0,6,2,7,0,35818023838246656,5,0,2,7,1,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P816L1312S2O0
namespace FifthStrict.CloudRoute.Crop.P816L2084S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,11,12,2,0,3,1,1,2,1,0,0] [0],.land 816 2084 0 0],[0,1,-5,-12655362110458644]⟩
def localLedger : Ledger := fun key => if key = (816,2084,0,0) then some [(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12655362110458644,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2084S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2084S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,11,5,12,2,2,6,1,1,10,1,0,0] [0],.land 816 2084 1 0],[0,1,-5,-12655362110458644]⟩
def localLedger : Ledger := fun key => if key = (816,2084,1,0) then some [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12655362110458644,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2084S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2084S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,11,8,12,2,2,6,1,1,10,1,0,0] [0],.land 816 2084 2 0],[0,1,-5,-12779118145915024]⟩
def localLedger : Ledger := fun key => if key = (816,2084,2,0) then some [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12779118145915024,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2084S2O0
namespace FifthStrict.CloudRoute.Crop.P816L2087S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 816 2087 0 0,.corner [1,72057594037927936,7,0,2,7,10,1,11,5,0] [0]],[0,1,-7,-9119825274222273]⟩
def localLedger : Ledger := fun key => if key = (816,2087,0,0) then some [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-9119825274222273),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2087S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2136S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 816 2136 1 0,.corner [1,72057594037927936,5,0,2,7,1,12,0] [0]],[0,1,-9,-2345907752074722]⟩
def localLedger : Ledger := fun key => if key = (816,2136,1,0) then some [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2345907752074722)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2136S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2140S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 816 2140 7 0,.corner [1,72057594037927936,8,0,2,7,1,11,8,5,12,1,1,0] [0]],[0,1,-7,-8816537743220396]⟩
def localLedger : Ledger := fun key => if key = (816,2140,7,0) then some [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-10763603109415486,-8816537743220396),(0,1359848396685639),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2140S7O0
namespace FifthStrict.CloudRoute.Crop.P816L2185S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,12,1,1,0] [0],.land 816 2185 1 0],[0,1,-7,-12541340335380848]⟩
def localLedger : Ledger := fun key => if key = (816,2185,1,0) then some [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-12541340335380848,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2185S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2200S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,8,12,2,0,3,1,1,2,1,0,0] [0],.land 816 2200 1 0],[0,1,-5,-12904593475565149]⟩
def localLedger : Ledger := fun key => if key = (816,2200,1,0) then some [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-12904593475565149,-10763603109415486),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2200S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2201S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,7958517471031995),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,8,12,1,3,0] [0],.land 816 2201 0 0],[0,1,-5,-12711623959307518]⟩
def localLedger : Ledger := fun key => if key = (816,2201,0,0) then some [(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,7958517471031995),(-2719696793371279,-1359848396685640),(-12711623959307518,-10763603109415486),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2201S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2211S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-679924198342820,0),(-11301783264886261,-10763603109415486),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,12,1,1,0] [0],.land 816 2211 0 0],[0,1,-7,-12495471353320065]⟩
def localLedger : Ledger := fun key => if key = (816,2211,0,0) then some [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-679924198342820,0),(-11301783264886261,-10763603109415486),(4079545190056917,4759469388399736),(-12495471353320065,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2211S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2211S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,38069060567749120,5,0,2,7,1,8,0,33988533470178816,4,0,2,7,1,0] [0],.corner [1,72057594037927936,6,0,2,7,10,1,12,1,1,0] [0],.land 816 2211 1 0,.corner [1,72057594037927936,7,0,2,7,10,11,1,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,3,-8,5123500300239685,-7,-12626003684919771,-5,-11665786524624495]⟩
def localLedger : Ledger := fun key => if key = (816,2211,1,0) then some [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-11665786524624495,-10763603109415486),(4079545190056917,5439393586742556),(-12626003684919771,-10763603109415486),(2719696793371278,5123500300239685),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2211S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2225S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,21272928461822464,6,7,1,8,5,0,2,0,43603968198252288,4,0,2,7,1,0,7180697377853184,5,0,2,7,1,8,0] [0],.corner [1,72057594037927936,4,0,2,7,1,0] [0],.land 816 2225 0 0],[0,1,2,-7,-12739338751126386,-5,-11737157409791242]⟩
def localLedger : Ledger := fun key => if key = (816,2225,0,0) then some [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11737157409791242,-11301783264886261),(2719696793371278,3399620991714097),(-12739338751126386,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2225S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2239S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(72510936958291515,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,7,1,0] [0],.land 816 2239 1 0],[0,1,-7,-12916320128418881]⟩
def localLedger : Ledger := fun key => if key = (816,2239,1,0) then some [(72510936958291515,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-12916320128418881,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P816L2239S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0816Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P816L1312S0O0.localLedger,P816L1312S0O0.packet,P816L1312S0O0.box),(P816L1312S1O0.localLedger,P816L1312S1O0.packet,P816L1312S1O0.box),(P816L1312S2O0.localLedger,P816L1312S2O0.packet,P816L1312S2O0.box),(P816L2084S0O0.localLedger,P816L2084S0O0.packet,P816L2084S0O0.box),(P816L2084S1O0.localLedger,P816L2084S1O0.packet,P816L2084S1O0.box),(P816L2084S2O0.localLedger,P816L2084S2O0.packet,P816L2084S2O0.box),(P816L2087S0O0.localLedger,P816L2087S0O0.packet,P816L2087S0O0.box),(P816L2136S1O0.localLedger,P816L2136S1O0.packet,P816L2136S1O0.box),(P816L2140S7O0.localLedger,P816L2140S7O0.packet,P816L2140S7O0.box),(P816L2185S1O0.localLedger,P816L2185S1O0.packet,P816L2185S1O0.box),(P816L2200S1O0.localLedger,P816L2200S1O0.packet,P816L2200S1O0.box),(P816L2201S0O0.localLedger,P816L2201S0O0.packet,P816L2201S0O0.box),(P816L2211S0O0.localLedger,P816L2211S0O0.packet,P816L2211S0O0.box),(P816L2211S1O0.localLedger,P816L2211S1O0.packet,P816L2211S1O0.box),(P816L2225S0O0.localLedger,P816L2225S0O0.packet,P816L2225S0O0.box),(P816L2239S1O0.localLedger,P816L2239S1O0.packet,P816L2239S1O0.box)]
private theorem batchOK_Part0816Block0000 : CropRoute.batchPackets batchRows_Part0816Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P816L1312S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L1312S0O0
namespace FifthStrict.CloudRoute.Crop.P816L1312S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L1312S1O0
namespace FifthStrict.CloudRoute.Crop.P816L1312S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L1312S2O0
namespace FifthStrict.CloudRoute.Crop.P816L2084S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2084S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2084S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2084S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2084S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2084S2O0
namespace FifthStrict.CloudRoute.Crop.P816L2087S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2087S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2136S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2136S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2140S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2140S7O0
namespace FifthStrict.CloudRoute.Crop.P816L2185S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2185S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2200S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2200S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2201S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2201S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2211S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2211S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2211S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2211S1O0
namespace FifthStrict.CloudRoute.Crop.P816L2225S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2225S0O0
namespace FifthStrict.CloudRoute.Crop.P816L2239S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0816Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0816Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P816L2239S1O0
