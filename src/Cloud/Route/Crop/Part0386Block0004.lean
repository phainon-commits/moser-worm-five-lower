import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P386L1317S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 386 1317 8 0,.corner [1,72057594037927936,6,11,0,2,1,6,10,1,3,0] [0]],[0,1,-7,-2382531744820439]⟩
def localLedger : Ledger := fun key => if key = (386,1317,8,0) then some [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-2382531744820439),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1317S8O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,7,8,1,9,10,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,8,1,9,10,0] [0],.land 386 1323 0 0,.corner [1,72057594037927936,6,11,8,2,1,9,10,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,8,2,1,10,0] [0]],[0,1,2,3,-9,3994810323355912,-7,-9302481907621196,-6,-21282390543087111,4,1,-2,152096111668611465,-4,-16790436864065024]⟩
def localLedger : Ledger := fun key => if key = (386,1323,0,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16790436864065024),(-4843621399236970,-4305441243766195),(-21282390543087111,-16318180760227671),(-9302481907621196,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,3994810323355912)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1323S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,7,8,2,1,9,10,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,11,8,1,9,10,0] [0],.land 386 1323 1 0,.corner [1,72057594037927936,6,11,8,2,1,9,10,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,6,11,8,2,1,9,10,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,3,-9,3550137145940336,-7,-9729578076123101,-6,-21200592203487136,4,-4,-16873099894793454]⟩
def localLedger : Ledger := fun key => if key = (386,1323,1,0) then some [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16873099894793454),(-5381801554707744,-4843621399236970),(-21200592203487136,-16318180760227671),(-9729578076123101,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,3550137145940336)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1323S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,5,1,9,10,2,1,4,1,1,5,1,0,0] [0],.land 386 1323 2 0],[0,1,-7,-10256414204564484]⟩
def localLedger : Ledger := fun key => if key = (386,1323,2,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10256414204564484,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1323S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,8,5,1,9,10,2,1,4,1,1,5,1,0,0] [0],.land 386 1323 3 0,.corner [1,72057594037927936,6,11,8,2,1,9,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,2,-9,4231544739928419,-7,-10263268322909372]⟩
def localLedger : Ledger := fun key => if key = (386,1323,3,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-10263268322909372,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4231544739928419)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1323S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,8,5,1,9,10,4,2,0,4,1,1,7,1,0,0] [0],.land 386 1323 4 0],[0,1,-7,-12321134489728762]⟩
def localLedger : Ledger := fun key => if key = (386,1323,4,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12321134489728762,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1323S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,1,9,10,4,2,0,3,1,1,8,1,0,0] [0],.land 386 1323 5 0],[0,1,-7,-12158499779409218]⟩
def localLedger : Ledger := fun key => if key = (386,1323,5,0) then some [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12158499779409218,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1323S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 386 1393 0 0,.corner [1,72057594037927936,7,11,8,2,1,6,7,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,-7,-1173186982354073]⟩
def localLedger : Ledger := fun key => if key = (386,1393,0,0) then some [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1173186982354073),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.land 386 1393 1 0,.corner [1,72057594037927936,7,11,8,2,1,6,7,10,2,0,3,1,1,8,1,0,0] [0]],[0,1,-7,-1173186982354073]⟩
def localLedger : Ledger := fun key => if key = (386,1393,1,0) then some [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1173186982354073),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [4,596975297800960,4,11,2,1,10,0,61487467257349632,6,11,0,2,1,9,10,2,1,4,1,1,2,1,0,0,368697568274176,5,11,2,1,3,10,0,9604453914503168,5,11,0,2,1,10,0] [0],.land 386 1393 3 0,.corner [1,72057594037927936,6,11,8,2,1,6,10,1,3,0] [0]],[0,1,2,-7,-1806608542168538,-5,-6401550537469334]⟩
def localLedger : Ledger := fun key => if key = (386,1393,3,0) then some [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6401550537469334,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1806608542168538),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 386 1393 4 0,.corner [1,72057594037927936,8,0,8,2,1,9,6,10,4,2,0,4,1,1,8,1,0,0] [0]],[0,1,-7,-286824532492031]⟩
def localLedger : Ledger := fun key => if key = (386,1393,4,0) then some [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-286824532492031),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 386 1393 5 0,.corner [1,72057594037927936,6,11,0,2,1,6,10,1,3,0] [0]],[0,1,-7,-3068821961380532]⟩
def localLedger : Ledger := fun key => if key = (386,1393,5,0) then some [(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-3068821961380532),(-10878787173485114,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [4,596975297800960,4,11,2,1,10,0,61487467257349632,6,11,0,2,1,9,10,2,1,4,1,1,2,1,0,0,368697568274176,5,11,2,1,3,10,0,9604453914503168,5,11,0,2,1,10,0] [0],.corner [1,72057594037927936,6,11,8,2,1,9,10,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,11,8,5,1,9,10,2,1,4,1,1,5,1,0,0] [0],.land 386 1393 6 0,.corner [1,72057594037927936,5,11,8,2,1,10,0] [0]],[0,1,2,3,-7,-11324533288475915,-6,-20886924055488155,-5,-6231709347170057,4,-4,-11743869574675874]⟩
def localLedger : Ledger := fun key => if key = (386,1393,6,0) then some [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-11743869574675874),(-6231709347170057,-4305441243766195),(-20886924055488155,-10878787173485114),(-11324533288475915,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S6O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,7,8,2,1,9,10,4,0,2,3,7,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,8,5,1,9,10,4,2,0,3,1,1,8,1,0,0] [0],.land 386 1393 7 0,.corner [1,72057594037927936,8,0,8,2,5,1,9,10,11,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-7,-14947063816842395,-6,-21466076158928895,3,-4,-11164987687212776]⟩
def localLedger : Ledger := fun key => if key = (386,1393,7,0) then some [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-11164987687212776),(-6458161865649292,-4305441243766195),(-21466076158928895,-10878787173485114),(-14947063816842395,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S7O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [4,596975297800960,4,11,2,1,10,0,61487467257349632,6,11,0,2,1,9,10,2,1,4,1,1,2,1,0,0,368697568274176,5,11,2,1,3,10,0,9604453914503168,5,11,0,2,1,10,0] [0],.land 386 1393 8 0,.corner [1,72057594037927936,6,11,8,2,1,6,10,1,3,0] [0]],[0,1,2,-7,-3828984902772368,-5,-6383986498922589]⟩
def localLedger : Ledger := fun key => if key = (386,1393,8,0) then some [(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6383986498922589,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-3828984902772368),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S8O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 386 1393 9 0,.corner [1,72057594037927936,8,0,8,2,1,9,6,10,4,2,0,4,1,1,8,1,0,0] [0]],[0,1,-7,-2831124134775738]⟩
def localLedger : Ledger := fun key => if key = (386,1393,9,0) then some [(66026219018932111,75458536021636699),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-2831124134775738),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L1393S9O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0386Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P386L1317S8O0.localLedger,P386L1317S8O0.packet,P386L1317S8O0.box),(P386L1323S0O0.localLedger,P386L1323S0O0.packet,P386L1323S0O0.box),(P386L1323S1O0.localLedger,P386L1323S1O0.packet,P386L1323S1O0.box),(P386L1323S2O0.localLedger,P386L1323S2O0.packet,P386L1323S2O0.box),(P386L1323S3O0.localLedger,P386L1323S3O0.packet,P386L1323S3O0.box),(P386L1323S4O0.localLedger,P386L1323S4O0.packet,P386L1323S4O0.box),(P386L1323S5O0.localLedger,P386L1323S5O0.packet,P386L1323S5O0.box),(P386L1393S0O0.localLedger,P386L1393S0O0.packet,P386L1393S0O0.box),(P386L1393S1O0.localLedger,P386L1393S1O0.packet,P386L1393S1O0.box),(P386L1393S3O0.localLedger,P386L1393S3O0.packet,P386L1393S3O0.box),(P386L1393S4O0.localLedger,P386L1393S4O0.packet,P386L1393S4O0.box),(P386L1393S5O0.localLedger,P386L1393S5O0.packet,P386L1393S5O0.box),(P386L1393S6O0.localLedger,P386L1393S6O0.packet,P386L1393S6O0.box),(P386L1393S7O0.localLedger,P386L1393S7O0.packet,P386L1393S7O0.box),(P386L1393S8O0.localLedger,P386L1393S8O0.packet,P386L1393S8O0.box),(P386L1393S9O0.localLedger,P386L1393S9O0.packet,P386L1393S9O0.box)]
private theorem batchOK_Part0386Block0004 : CropRoute.batchPackets batchRows_Part0386Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P386L1317S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1317S8O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1323S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1323S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1323S2O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1323S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1323S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1323S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1323S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S0O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S1O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S3O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S4O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S5O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S6O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S7O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S8O0
namespace FifthStrict.CloudRoute.Crop.P386L1393S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L1393S9O0
