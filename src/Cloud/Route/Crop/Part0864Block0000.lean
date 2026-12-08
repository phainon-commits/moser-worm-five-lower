import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P864L231S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 864 231 0 0,.corner [1,72057594037927936,7,0,9,2,7,1,5,12,2,2,5,1,1,7,1,0,0] [0]],[0,1,-6,4842536932446698]⟩
def localLedger : Ledger := fun key => if key = (864,231,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-13454503886769358,-12916323731298583),(0,4842536932446698),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P864L231S0O0
namespace FifthStrict.CloudRoute.Crop.P864L231S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 864 231 1 0,.corner [1,72057594037927936,6,0,2,7,1,11,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,8,5,12,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,5,12,2,2,5,1,1,7,1,0,0] [0]],[0,1,-9,-402510117416163,2,-7,-9028562169645416,3,-6,4587734074169181]⟩
def localLedger : Ledger := fun key => if key = (864,231,1,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,4587734074169181),(-12916323731298583,-9028562169645416),(-2719696793371279,0),(-4305441243766195,-402510117416163)] else (none)
end FifthStrict.CloudRoute.Crop.P864L231S1O0
namespace FifthStrict.CloudRoute.Crop.P864L231S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,7,1,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,11,12,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,2,2,6,1,1,2,1,0,0] [0],.land 864 231 8 0],[0,1,2,3,-7,-14902825498134690,1,-6,3449364600678294,-5,-14436093329456283,-4,2173758557038410]⟩
def localLedger : Ledger := fun key => if key = (864,231,8,0) then some [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(2173758557038410,5439393586742556),(-14436093329456283,-12916323731298583),(0,3449364600678294),(-14902825498134690,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P864L231S8O0
namespace FifthStrict.CloudRoute.Crop.P864L231S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,7,1,0] [0],.corner [1,72057594037927936,7,0,9,2,7,1,11,12,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,0,9,6,2,7,1,11,12,2,2,6,1,1,2,1,0,0] [0],.land 864 231 9 0,.corner [1,72057594037927936,7,0,9,2,7,1,11,12,2,2,5,1,1,7,1,0,0] [0]],[0,1,2,3,-7,-15817627639211621,4,-6,4415151812992701,-5,-14716367106074326,-4,1231158037333527]⟩
def localLedger : Ledger := fun key => if key = (864,231,9,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(0,4415151812992701),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P864L231S9O0
namespace FifthStrict.CloudRoute.Crop.P864L310S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,7,1,4,12,2,2,6,1,1,2,1,0,0] [0],.land 864 310 0 0],[0,1,-7,-8025761853577487]⟩
def localLedger : Ledger := fun key => if key = (864,310,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P864L310S0O0
namespace FifthStrict.CloudRoute.Crop.P864L310S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,7,1,4,12,2,2,6,1,1,2,1,0,0] [0],.land 864 310 1 0],[0,1,-7,-8393361507834155]⟩
def localLedger : Ledger := fun key => if key = (864,310,1,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P864L310S1O0
namespace FifthStrict.CloudRoute.Crop.P864L317S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,7,1,3,4,12,2,1,6,1,1,6,1,2,0,3,1,1,6,1,0,0,0] [0],.land 864 317 0 0],[0,1,-7,-8605109953674010]⟩
def localLedger : Ledger := fun key => if key = (864,317,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8605109953674010,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P864L317S0O0
namespace FifthStrict.CloudRoute.Crop.P864L627S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52747077583875328,6,2,1,4,12,0,9,0,19310516454052608,7,2,1,11,4,12,0,9,0] [0],.land 864 627 0 0],[0,1,-5,-11901535193310563]⟩
def localLedger : Ledger := fun key => if key = (864,627,0,0) then some [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-11901535193310563,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P864L627S0O0
namespace FifthStrict.CloudRoute.Crop.P864L700S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,7958517471031995),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,1,11,4,12,0,9,2,0,3,1,1,1,1,0,0] [0],.land 864 700 0 0],[0,1,-5,-12331527356516852]⟩
def localLedger : Ledger := fun key => if key = (864,700,0,0) then some [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,7958517471031995),(0,2719696793371278),(-12331527356516852,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P864L700S0O0
namespace FifthStrict.CloudRoute.Crop.P864L710S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,1,11,4,12,0,9,2,2,0,4,1,1,11,1,0,0] [0],.land 864 710 2 0,.corner [1,72057594037927936,7,0,9,2,1,11,8,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,-5669335854501048,-5,-10242329106657890]⟩
def localLedger : Ledger := fun key => if key = (864,710,2,0) then some [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10242329106657890,-8610882487532389),(0,2719696793371278),(-8610882487532389,-5669335854501048),(-1359848396685640,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P864L710S2O0
namespace FifthStrict.CloudRoute.Crop.P864L710S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,1,11,4,12,0,9,2,2,0,4,1,1,11,1,0,0] [0],.land 864 710 3 0],[0,1,-5,-10719356143796496]⟩
def localLedger : Ledger := fun key => if key = (864,710,3,0) then some [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10719356143796496,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P864L710S3O0
namespace FifthStrict.CloudRoute.Crop.P864L813S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 864 813 0 0,.corner [1,72057594037927936,6,0,2,1,8,5,12,0] [0]],[0,1,-7,-4513574560113166]⟩
def localLedger : Ledger := fun key => if key = (864,813,0,0) then some [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4513574560113166),(-679924198342820,0),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P864L813S0O0
namespace FifthStrict.CloudRoute.Crop.P864L873S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,1768559438007110),(8159090380113834,9518938776799473),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.land 864 873 0 0],[0,1,-5,-10697016848492858]⟩
def localLedger : Ledger := fun key => if key = (864,873,0,0) then some [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,1768559438007110),(8159090380113834,9518938776799473),(-10697016848492858,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P864L873S0O0
namespace FifthStrict.CloudRoute.Crop.P864L873S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,1768559438007110),(8159090380113834,9518938776799473),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.land 864 873 1 0],[0,1,-5,-10697016848492858]⟩
def localLedger : Ledger := fun key => if key = (864,873,1,0) then some [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,1768559438007110),(8159090380113834,9518938776799473),(-10697016848492858,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P864L873S1O0
namespace FifthStrict.CloudRoute.Crop.P864L873S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.land 864 873 2 0],[0,1,-5,-10709227728378525]⟩
def localLedger : Ledger := fun key => if key = (864,873,2,0) then some [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-10709227728378525,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P864L873S2O0
namespace FifthStrict.CloudRoute.Crop.P864L873S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,8,5,0] [0],.land 864 873 3 0],[0,1,-5,-7491237179852257]⟩
def localLedger : Ledger := fun key => if key = (864,873,3,0) then some [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-7491237179852257,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)] else (none)
end FifthStrict.CloudRoute.Crop.P864L873S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0864Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P864L231S0O0.localLedger,P864L231S0O0.packet,P864L231S0O0.box),(P864L231S1O0.localLedger,P864L231S1O0.packet,P864L231S1O0.box),(P864L231S8O0.localLedger,P864L231S8O0.packet,P864L231S8O0.box),(P864L231S9O0.localLedger,P864L231S9O0.packet,P864L231S9O0.box),(P864L310S0O0.localLedger,P864L310S0O0.packet,P864L310S0O0.box),(P864L310S1O0.localLedger,P864L310S1O0.packet,P864L310S1O0.box),(P864L317S0O0.localLedger,P864L317S0O0.packet,P864L317S0O0.box),(P864L627S0O0.localLedger,P864L627S0O0.packet,P864L627S0O0.box),(P864L700S0O0.localLedger,P864L700S0O0.packet,P864L700S0O0.box),(P864L710S2O0.localLedger,P864L710S2O0.packet,P864L710S2O0.box),(P864L710S3O0.localLedger,P864L710S3O0.packet,P864L710S3O0.box),(P864L813S0O0.localLedger,P864L813S0O0.packet,P864L813S0O0.box),(P864L873S0O0.localLedger,P864L873S0O0.packet,P864L873S0O0.box),(P864L873S1O0.localLedger,P864L873S1O0.packet,P864L873S1O0.box),(P864L873S2O0.localLedger,P864L873S2O0.packet,P864L873S2O0.box),(P864L873S3O0.localLedger,P864L873S3O0.packet,P864L873S3O0.box)]
private theorem batchOK_Part0864Block0000 : CropRoute.batchPackets batchRows_Part0864Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P864L231S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L231S0O0
namespace FifthStrict.CloudRoute.Crop.P864L231S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L231S1O0
namespace FifthStrict.CloudRoute.Crop.P864L231S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L231S8O0
namespace FifthStrict.CloudRoute.Crop.P864L231S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L231S9O0
namespace FifthStrict.CloudRoute.Crop.P864L310S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L310S0O0
namespace FifthStrict.CloudRoute.Crop.P864L310S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L310S1O0
namespace FifthStrict.CloudRoute.Crop.P864L317S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L317S0O0
namespace FifthStrict.CloudRoute.Crop.P864L627S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L627S0O0
namespace FifthStrict.CloudRoute.Crop.P864L700S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L700S0O0
namespace FifthStrict.CloudRoute.Crop.P864L710S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L710S2O0
namespace FifthStrict.CloudRoute.Crop.P864L710S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L710S3O0
namespace FifthStrict.CloudRoute.Crop.P864L813S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L813S0O0
namespace FifthStrict.CloudRoute.Crop.P864L873S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L873S0O0
namespace FifthStrict.CloudRoute.Crop.P864L873S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L873S1O0
namespace FifthStrict.CloudRoute.Crop.P864L873S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L873S2O0
namespace FifthStrict.CloudRoute.Crop.P864L873S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0864Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0864Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P864L873S3O0
