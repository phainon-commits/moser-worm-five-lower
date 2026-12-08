import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L8621S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,7,8,2,1,11,0] [0],.corner [1,72057594037927936,5,4,7,8,1,11,0] [0]],[0,1,-2,159170349420639905]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L8621S4O0
namespace FifthStrict.CloudRoute.Crop.P256L8621S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,7,8,1,11,0] [0],.land 256 8621 5 0],[0,1,-7,-14042629322395641]⟩
def localLedger : Ledger := fun key => if key = (256,8621,5,0) then some [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-14042629322395641,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8621S5O0
namespace FifthStrict.CloudRoute.Crop.P256L8621S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,8,1,11,0] [0],.land 256 8621 7 0],[0,1,-7,-14099917271383614]⟩
def localLedger : Ledger := fun key => if key = (256,8621,7,0) then some [(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14099917271383614,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8621S7O0
namespace FifthStrict.CloudRoute.Crop.P256L8688S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,8,5,1,11,1,1,0] [0],.land 256 8688 0 0],[0,1,-7,-12593103628633934]⟩
def localLedger : Ledger := fun key => if key = (256,8688,0,0) then some [(61310060517579817,63668139768255964),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12593103628633934,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8688S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8702S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(65436699206263074,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7516377611530217),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 256 8702 0 0,.corner [1,72057594037927936,7,0,9,8,5,1,11,4,1,5,0] [0]],[0,1,-9,-1141256100708046]⟩
def localLedger : Ledger := fun key => if key = (256,8702,0,0) then some [(65436699206263074,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7516377611530217),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-2152720621883098,-1141256100708046)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8702S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8715S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 8715 0 0,.corner [1,72057594037927936,8,4,0,9,8,2,1,11,6,2,1,5,1,1,9,1,0,0] [0]],[0,1,-7,-4997090383594887]⟩
def localLedger : Ledger := fun key => if key = (256,8715,0,0) then some [(63668139768255964,66026219018932111),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4997090383594887),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8715S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8715S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 8715 5 0,.corner [1,72057594037927936,7,4,0,9,2,1,11,6,2,1,4,1,1,9,1,0,0] [0]],[0,1,-7,-5480747439960923]⟩
def localLedger : Ledger := fun key => if key = (256,8715,5,0) then some [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5480747439960923),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8715S5O0
namespace FifthStrict.CloudRoute.Crop.P256L8829S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 256 8829 0 0,.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0]],[0,1,2,-9,-135155546833179,-7,-10674699170467431,0,-5,-2477876912099545]⟩
def localLedger : Ledger := fun key => if key = (256,8829,0,0) then some [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-4305441243766195,-2477876912099545),(-16318180760227671,-13598483966856393),(-10674699170467431,-8610882487532389),(-3399620991714099,-2719696793371279),(-2152720621883098,-135155546833179)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8829S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8865S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 256 8865 3 0],[0,1,-7,-8175612826138762]⟩
def localLedger : Ledger := fun key => if key = (256,8865,3,0) then some [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8175612826138762,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8865S3O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,2,1,0] [0],.land 256 8951 0 0],[0,1,-5,-15489760542307467]⟩
def localLedger : Ledger := fun key => if key = (256,8951,0,0) then some [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-15489760542307467,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8951S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,31158108213027328,6,1,4,0,9,2,10,2,0,3,1,1,4,1,0,0,12588325567341568,7,10,1,11,4,0,9,2,2,0,2,1,1,1,1,0,2,0,3,1,1,4,1,0,0,8958133063390208,6,10,1,11,0,9,2,2,0,3,1,1,1,1,0,0,19353027194168832,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,8,2,1,4,0] [0],.corner [1,72057594037927936,8,0,8,2,5,10,1,6,4,2,2,6,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,0,8,2,10,1,0] [0],.corner [1,72057594037927936,6,0,8,2,5,1,6,2,0,3,1,1,8,1,0,0] [0]],[0,0,0,1,2,-6,-16318180760227671,-1,61310060517579817,-9,-6458161865649292,-4,-16318180760227671,0,0,0,0,0,0,3,0,-5,-12916323731298583,0,-3,8842797190035550,0,-3,10611356628042660,-9,-4843621399236970,-1,63668139768255964,-9,-5381801554707744,0,0,4,-1,63668139768255964,-9,-5381801554707744,-6,-16318180760227671,-1,61310060517579817,-9,-6458161865649292,-4,-16318180760227671,-2,134410517288540364]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L8951S1O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,6,7,0] [0],.land 256 8951 2 0],[0,1,-5,-13159898575273110]⟩
def localLedger : Ledger := fun key => if key = (256,8951,2,0) then some [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13159898575273110,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8951S2O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [4,31158108213027328,6,1,4,0,9,2,10,2,0,3,1,1,4,1,0,0,12588325567341568,7,10,1,11,4,0,9,2,2,0,2,1,1,1,1,0,2,0,3,1,1,4,1,0,0,8958133063390208,6,10,1,11,0,9,2,2,0,3,1,1,1,1,0,0,19353027194168832,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,6,7,2,0,3,1,1,9,1,0,0] [6,2,0,10,0,12,0,4,8,0,0,0,0],.corner [1,72057594037927936,7,0,9,2,10,1,6,7,2,1,4,1,1,2,1,0,0] [0]],[0,1,-4,-16318180760227671,0,2,-4,-16318180760227671,-2,134410517288540364]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L8951S3O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,10,1,0] [0],.land 256 8951 7 0],[0,1,-5,-15653009903904154]⟩
def localLedger : Ledger := fun key => if key = (256,8951,7,0) then some [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15653009903904154,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8951S7O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,5,10,1,6,2,0,3,1,1,9,1,0,0] [0],.land 256 8951 8 0],[0,1,-5,-16068952277424927]⟩
def localLedger : Ledger := fun key => if key = (256,8951,8,0) then some [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-16068952277424927,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8951S8O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,6,7,2,0,3,1,1,9,1,0,0] [0],.land 256 8951 9 0],[0,1,-5,-13036079129133977]⟩
def localLedger : Ledger := fun key => if key = (256,8951,9,0) then some [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13036079129133977,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L8951S9O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0018 : List (Ledger × CropRoute.Packet × Box) := [(P256L8621S4O0.localLedger,P256L8621S4O0.packet,P256L8621S4O0.box),(P256L8621S5O0.localLedger,P256L8621S5O0.packet,P256L8621S5O0.box),(P256L8621S7O0.localLedger,P256L8621S7O0.packet,P256L8621S7O0.box),(P256L8688S0O0.localLedger,P256L8688S0O0.packet,P256L8688S0O0.box),(P256L8702S0O0.localLedger,P256L8702S0O0.packet,P256L8702S0O0.box),(P256L8715S0O0.localLedger,P256L8715S0O0.packet,P256L8715S0O0.box),(P256L8715S5O0.localLedger,P256L8715S5O0.packet,P256L8715S5O0.box),(P256L8829S0O0.localLedger,P256L8829S0O0.packet,P256L8829S0O0.box),(P256L8865S3O0.localLedger,P256L8865S3O0.packet,P256L8865S3O0.box),(P256L8951S0O0.localLedger,P256L8951S0O0.packet,P256L8951S0O0.box),(P256L8951S1O0.localLedger,P256L8951S1O0.packet,P256L8951S1O0.box),(P256L8951S2O0.localLedger,P256L8951S2O0.packet,P256L8951S2O0.box),(P256L8951S3O0.localLedger,P256L8951S3O0.packet,P256L8951S3O0.box),(P256L8951S7O0.localLedger,P256L8951S7O0.packet,P256L8951S7O0.box),(P256L8951S8O0.localLedger,P256L8951S8O0.packet,P256L8951S8O0.box),(P256L8951S9O0.localLedger,P256L8951S9O0.packet,P256L8951S9O0.box)]
private theorem batchOK_Part0256Block0018 : CropRoute.batchPackets batchRows_Part0256Block0018 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L8621S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8621S4O0
namespace FifthStrict.CloudRoute.Crop.P256L8621S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8621S5O0
namespace FifthStrict.CloudRoute.Crop.P256L8621S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8621S7O0
namespace FifthStrict.CloudRoute.Crop.P256L8688S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8688S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8702S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8702S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8715S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8715S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8715S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8715S5O0
namespace FifthStrict.CloudRoute.Crop.P256L8829S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8829S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8865S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8865S3O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S0O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S1O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S2O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S3O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S7O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S8O0
namespace FifthStrict.CloudRoute.Crop.P256L8951S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0018 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0018 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L8951S9O0
