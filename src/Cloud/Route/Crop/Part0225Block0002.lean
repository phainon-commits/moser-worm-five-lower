import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P225L266S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,3,4,10,0] [2,1,0,0,0],.corner [1,72057594037927936,5,0,5,1,3,10,0] [10,2,0,0,0]],[0,1,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L266S0O0
namespace FifthStrict.CloudRoute.Crop.P225L266S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-13992684042240132,-13454503886769358),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,3,4,10,0] [2,0,0],.corner [1,72057594037927936,5,0,5,1,3,10,0] [0]],[0,1,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L266S1O0
namespace FifthStrict.CloudRoute.Crop.P225L266S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 225 266 3 0,.corner [1,72057594037927936,6,0,5,1,3,4,10,2,0,3,1,1,5,1,0,0] [0]],[0,1,-5,-4602966328972858]⟩
def localLedger : Ledger := fun key => if key = (225,266,3,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4602966328972858),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P225L266S3O0
namespace FifthStrict.CloudRoute.Crop.P225L266S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 225 266 5 0,.corner [1,72057594037927936,5,0,5,3,4,10,0] [0]],[0,1,-5,-4792581564228023]⟩
def localLedger : Ledger := fun key => if key = (225,266,5,0) then some [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4792581564228023),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P225L266S5O0
namespace FifthStrict.CloudRoute.Crop.P225L266S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,6,3,4,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,6,3,10,0] [0],.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,6,0,5,6,3,4,10,0] [0],.corner [1,72057594037927936,6,0,5,6,1,3,10,0] [10,2,12,0,0,0,0],.corner [1,72057594037927936,5,0,5,6,3,10,0] [10,2,0,0,0],.corner [1,72057594037927936,7,0,2,5,6,1,3,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,11,5,6,3,10,2,2,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,5,0,11,5,3,10,0] [0]],[0,1,2,3,0,4,5,-4,19037877553598947,6,7,8,1,-9,-2152720621883098,-8,-2719696793371279,1,-6,19037877553598947,-4,19037877553598947,-7,-13454503886769358,-1,70742377520284405,-7,-13992684042240132,-2,82238013867330617,-3,219301370312881648,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L266S7O0
namespace FifthStrict.CloudRoute.Crop.P225L281S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,12,1,4,0] [0],.land 225 281 1 0],[0,1,-9,-16067672534554814]⟩
def localLedger : Ledger := fun key => if key = (225,281,1,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16067672534554814,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S1O0
namespace FifthStrict.CloudRoute.Crop.P225L281S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,9,3,1,7,10,11,2,2,6,1,1,3,1,0,0] [0],.land 225 281 2 0],[0,1,-5,-16280318097440441]⟩
def localLedger : Ledger := fun key => if key = (225,281,2,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-16280318097440441,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S2O0
namespace FifthStrict.CloudRoute.Crop.P225L281S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,9,3,1,7,10,2,0,2,1,1,2,1,0,2,0,3,1,1,3,1,0,0] [0],.land 225 281 4 0],[0,1,-5,-14776875308939855]⟩
def localLedger : Ledger := fun key => if key = (225,281,4,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-14776875308939855,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S4O0
namespace FifthStrict.CloudRoute.Crop.P225L281S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.corner [1,72057594037927936,8,0,11,12,9,5,1,7,10,2,2,7,1,1,9,1,2,3,5,1,1,7,1,0,0,0] [0],.land 225 281 9 0,.corner [1,72057594037927936,7,0,2,5,1,7,10,11,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,3,-9,-12045288652264348,-9,-15994433916550604,0,-6,16811375359740566,-5,-11831452697925215]⟩
def localLedger : Ledger := fun key => if key = (225,281,9,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-11831452697925215,-8610882487532389),(10878787173485113,16811375359740566),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-15994433916550604,-12045288652264348)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S9O0
namespace FifthStrict.CloudRoute.Crop.P225L281S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,7,0] [0],.corner [1,72057594037927936,8,0,11,12,5,3,1,7,10,2,2,7,1,1,5,1,2,1,5,1,1,3,1,0,0,0] [0],.land 225 281 10 0,.corner [1,72057594037927936,5,0,2,5,3,10,0] [0]],[0,1,2,3,-9,-8786405419121555,-9,-16141765755624313,-5,-14735562528550090]⟩
def localLedger : Ledger := fun key => if key = (225,281,10,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-14735562528550090,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16141765755624313,-8786405419121555)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S10O0
namespace FifthStrict.CloudRoute.Crop.P225L281S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,1,7,0] [0],.corner [1,72057594037927936,6,0,12,9,1,7,10,1,1,0] [0],.land 225 281 11 0,.corner [1,72057594037927936,8,0,2,5,9,1,7,10,11,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,2,12,9,1,7,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,2,12,5,6,1,7,10,2,0,4,1,1,2,1,0,0] [0]],[0,0,1,2,3,-9,-12109901255686277,-9,-16401861244183916,4,-8,-151230875487101,5,-6,16603557655655480,-5,-11340140963344530,-4,11033276493374609]⟩
def localLedger : Ledger := fun key => if key = (225,281,11,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(11033276493374609,16318180760227669),(-11340140963344530,-8610882487532389),(10878787173485113,16603557655655480),(-12916323731298583,-10763603109415486),(-5439393586742557,-151230875487101),(-16401861244183916,-12109901255686277)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S11O0
namespace FifthStrict.CloudRoute.Crop.P225L281S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,3,7,0] [0],.land 225 281 12 0],[0,1,-5,-14735562528550090]⟩
def localLedger : Ledger := fun key => if key = (225,281,12,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-14735562528550090,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S12O0
namespace FifthStrict.CloudRoute.Crop.P225L281S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,11,12,1,4,0] [0],.land 225 281 13 0],[0,1,-9,-16067672534554814]⟩
def localLedger : Ledger := fun key => if key = (225,281,13,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16067672534554814,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S13O0
namespace FifthStrict.CloudRoute.Crop.P225L281S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,12,3,4,10,0] [0],.land 225 281 14 0],[0,1,-9,-16067720813142819]⟩
def localLedger : Ledger := fun key => if key = (225,281,14,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16067720813142819,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L281S14O0
namespace FifthStrict.CloudRoute.Crop.P225L284S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,12,9,1,3,4,0,1,1,0] [0],.land 225 284 0 0],[0,1,-9,-15970073405734202]⟩
def localLedger : Ledger := fun key => if key = (225,284,0,0) then some [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-15970073405734202,-8610882487532389)] else (none)
end FifthStrict.CloudRoute.Crop.P225L284S0O0
namespace FifthStrict.CloudRoute.Crop.P225L284S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,1,10,11,0,12,9,2,1,4,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,11,2,9,3,7,10,2,0,3,1,1,2,1,0,0] [2,0,10,0,0],.corner [1,72057594037927936,4,0,2,1,7,0] [0]],[0,0,1,-3,194541538180782106,-3,191004419304767886,2,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P225L284S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0225Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P225L266S0O0.localLedger,P225L266S0O0.packet,P225L266S0O0.box),(P225L266S1O0.localLedger,P225L266S1O0.packet,P225L266S1O0.box),(P225L266S3O0.localLedger,P225L266S3O0.packet,P225L266S3O0.box),(P225L266S5O0.localLedger,P225L266S5O0.packet,P225L266S5O0.box),(P225L266S7O0.localLedger,P225L266S7O0.packet,P225L266S7O0.box),(P225L281S1O0.localLedger,P225L281S1O0.packet,P225L281S1O0.box),(P225L281S2O0.localLedger,P225L281S2O0.packet,P225L281S2O0.box),(P225L281S4O0.localLedger,P225L281S4O0.packet,P225L281S4O0.box),(P225L281S9O0.localLedger,P225L281S9O0.packet,P225L281S9O0.box),(P225L281S10O0.localLedger,P225L281S10O0.packet,P225L281S10O0.box),(P225L281S11O0.localLedger,P225L281S11O0.packet,P225L281S11O0.box),(P225L281S12O0.localLedger,P225L281S12O0.packet,P225L281S12O0.box),(P225L281S13O0.localLedger,P225L281S13O0.packet,P225L281S13O0.box),(P225L281S14O0.localLedger,P225L281S14O0.packet,P225L281S14O0.box),(P225L284S0O0.localLedger,P225L284S0O0.packet,P225L284S0O0.box),(P225L284S1O0.localLedger,P225L284S1O0.packet,P225L284S1O0.box)]
private theorem batchOK_Part0225Block0002 : CropRoute.batchPackets batchRows_Part0225Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P225L266S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L266S0O0
namespace FifthStrict.CloudRoute.Crop.P225L266S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L266S1O0
namespace FifthStrict.CloudRoute.Crop.P225L266S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L266S3O0
namespace FifthStrict.CloudRoute.Crop.P225L266S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L266S5O0
namespace FifthStrict.CloudRoute.Crop.P225L266S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L266S7O0
namespace FifthStrict.CloudRoute.Crop.P225L281S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S1O0
namespace FifthStrict.CloudRoute.Crop.P225L281S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S2O0
namespace FifthStrict.CloudRoute.Crop.P225L281S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S4O0
namespace FifthStrict.CloudRoute.Crop.P225L281S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S9O0
namespace FifthStrict.CloudRoute.Crop.P225L281S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S10O0
namespace FifthStrict.CloudRoute.Crop.P225L281S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S11O0
namespace FifthStrict.CloudRoute.Crop.P225L281S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S12O0
namespace FifthStrict.CloudRoute.Crop.P225L281S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S13O0
namespace FifthStrict.CloudRoute.Crop.P225L281S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L281S14O0
namespace FifthStrict.CloudRoute.Crop.P225L284S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S0O0
namespace FifthStrict.CloudRoute.Crop.P225L284S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0225Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0225Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P225L284S1O0
