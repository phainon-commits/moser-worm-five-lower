import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L9008S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(162707468296654125,166244587172668345),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,9,2,10,1,0] [0],.corner [1,72057594037927936,8,0,7,8,2,10,1,11,4,2,0,4,1,1,7,1,0,0] [0],.corner [2,44245905232550400,6,0,8,10,1,11,4,0,27811688805377536,6,4,0,9,2,10,1,0] [0],.corner [1,72057594037927936,5,0,8,10,1,4,0] [0],.corner [1,72057594037927936,7,0,7,8,10,1,11,4,1,1,0] [0],.corner [1,72057594037927936,6,0,8,10,1,11,4,0] [0]],[0,0,1,0,0,2,-3,6189958033024885,-1,60131020892241743,-6,-14958332363542032,-9,-2421810699618486,-9,-2690900777353873,3,-8,-1359848396685640,0,0,4,0,0,5,-3,6189958033024885,-1,60131020892241743,-6,-14958332363542032,-9,-2421810699618486,-9,-2690900777353873,3,-8,-1359848396685640,-2,164476027734661235]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L9008S2O0
namespace FifthStrict.CloudRoute.Crop.P256L9008S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(166244587172668345,169781706048682566),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,9,2,10,1,0] [0],.corner [1,72057594037927936,6,0,8,10,1,11,4,2,1,4,1,1,10,1,0,0] [6,0,0],.corner [1,72057594037927936,6,0,7,8,10,1,4,1,3,0] [0],.corner [1,72057594037927936,7,0,7,8,10,1,11,4,2,0,3,1,1,7,1,0,0] [0]],[0,0,1,-9,-2421810699618486,-9,-2690900777353873,2,-8,-1359848396685640,0,0,3,-9,-2421810699618486,-9,-2690900777353873,2,-8,-1359848396685640,-2,168013146610675455]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L9008S3O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,10,1,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,1,6,4,2,0,4,1,1,9,1,0,0] [0],.land 256 9012 0 0,.corner [1,72057594037927936,7,0,2,8,10,1,6,4,2,0,3,1,1,2,1,0,0] [0]],[0,0,1,2,-9,-3348916314589422,3,-8,-538708337635072,-7,-13987139930954853,0,-6,-8926400353970323,-4,-15550954733468236]⟩
def localLedger : Ledger := fun key => if key = (256,9012,0,0) then some [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-15550954733468236,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8926400353970323),(-13987139930954853,-12916323731298583),(-2719696793371279,-538708337635072),(-3348916314589422,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9012S0O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,10,1,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,8,10,1,6,4,2,0,3,1,1,2,1,0,0] [0],.land 256 9012 1 0],[0,1,2,-9,-3907279081574280,-7,-14544765548752703]⟩
def localLedger : Ledger := fun key => if key = (256,9012,1,0) then some [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-14544765548752703,-12916323731298583),(-2719696793371279,0),(-3907279081574280,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9012S1O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,10,1,4,0] [0],.land 256 9012 2 0],[0,1,-7,-16770181474380964]⟩
def localLedger : Ledger := fun key => if key = (256,9012,2,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770181474380964,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9012S2O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,10,1,4,0] [0],.land 256 9012 3 0,.corner [1,72057594037927936,6,0,2,8,10,1,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-14959451237833455,2,-6,-7256463450413521,2,-5,-9030335507034689]⟩
def localLedger : Ledger := fun key => if key = (256,9012,3,0) then some [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030335507034689),(-10878787173485114,-7256463450413521),(-14959451237833455,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9012S3O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,6,4,0] [0],.land 256 9012 4 0],[0,1,0,-7,-10311524573060631,-5,-10316296226937823]⟩
def localLedger : Ledger := fun key => if key = (256,9012,4,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10316296226937823,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10311524573060631),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9012S4O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 256 9012 5 0,.corner [1,72057594037927936,6,0,2,10,1,6,4,0] [0]],[0,1,-7,-9473770734984694]⟩
def localLedger : Ledger := fun key => if key = (256,9012,5,0) then some [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9473770734984694),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9012S5O0
namespace FifthStrict.CloudRoute.Crop.P256L9050S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 256 9050 1 0,.corner [1,72057594037927936,6,4,2,10,1,6,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-13153363672069809]⟩
def localLedger : Ledger := fun key => if key = (256,9050,1,0) then some [(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-13153363672069809),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9050S1O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,10,1,4,2,1,4,1,1,5,1,0,0] [0],.land 256 9061 0 0],[0,1,-7,-16838561248819196]⟩
def localLedger : Ledger := fun key => if key = (256,9061,0,0) then some [(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16838561248819196,-15069044353181680),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S0O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,8,5,1,0] [0],.land 256 9061 2 0],[0,1,-7,-17149264947399456]⟩
def localLedger : Ledger := fun key => if key = (256,9061,2,0) then some [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17149264947399456,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S2O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,8,10,1,0] [0],.land 256 9061 3 0],[0,1,-7,-16451179623271295]⟩
def localLedger : Ledger := fun key => if key = (256,9061,3,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16451179623271295,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S3O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,8,10,1,0] [0],.land 256 9061 4 0],[0,1,-7,-16765591405640748]⟩
def localLedger : Ledger := fun key => if key = (256,9061,4,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16765591405640748,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S4O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,6,4,2,1,4,1,1,10,1,0,0] [0],.land 256 9061 5 0],[0,1,-5,-12464770494804265]⟩
def localLedger : Ledger := fun key => if key = (256,9061,5,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12464770494804265,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S5O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,5,10,1,4,2,1,5,1,1,8,1,0,0] [0],.land 256 9061 6 0],[0,1,-7,-16904470888933808]⟩
def localLedger : Ledger := fun key => if key = (256,9061,6,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16904470888933808,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S6O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,6,0] [0],.land 256 9061 7 0,.corner [1,72057594037927936,7,0,2,8,10,1,6,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-13182321457385831,-5,-12447612861087894]⟩
def localLedger : Ledger := fun key => if key = (256,9061,7,0) then some [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12447612861087894,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-13182321457385831),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P256L9061S7O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0023 : List (Ledger × CropRoute.Packet × Box) := [(P256L9008S2O0.localLedger,P256L9008S2O0.packet,P256L9008S2O0.box),(P256L9008S3O0.localLedger,P256L9008S3O0.packet,P256L9008S3O0.box),(P256L9012S0O0.localLedger,P256L9012S0O0.packet,P256L9012S0O0.box),(P256L9012S1O0.localLedger,P256L9012S1O0.packet,P256L9012S1O0.box),(P256L9012S2O0.localLedger,P256L9012S2O0.packet,P256L9012S2O0.box),(P256L9012S3O0.localLedger,P256L9012S3O0.packet,P256L9012S3O0.box),(P256L9012S4O0.localLedger,P256L9012S4O0.packet,P256L9012S4O0.box),(P256L9012S5O0.localLedger,P256L9012S5O0.packet,P256L9012S5O0.box),(P256L9050S1O0.localLedger,P256L9050S1O0.packet,P256L9050S1O0.box),(P256L9061S0O0.localLedger,P256L9061S0O0.packet,P256L9061S0O0.box),(P256L9061S2O0.localLedger,P256L9061S2O0.packet,P256L9061S2O0.box),(P256L9061S3O0.localLedger,P256L9061S3O0.packet,P256L9061S3O0.box),(P256L9061S4O0.localLedger,P256L9061S4O0.packet,P256L9061S4O0.box),(P256L9061S5O0.localLedger,P256L9061S5O0.packet,P256L9061S5O0.box),(P256L9061S6O0.localLedger,P256L9061S6O0.packet,P256L9061S6O0.box),(P256L9061S7O0.localLedger,P256L9061S7O0.packet,P256L9061S7O0.box)]
private theorem batchOK_Part0256Block0023 : CropRoute.batchPackets batchRows_Part0256Block0023 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L9008S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9008S2O0
namespace FifthStrict.CloudRoute.Crop.P256L9008S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9008S3O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9012S0O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9012S1O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9012S2O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9012S3O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9012S4O0
namespace FifthStrict.CloudRoute.Crop.P256L9012S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9012S5O0
namespace FifthStrict.CloudRoute.Crop.P256L9050S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9050S1O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S0O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S2O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S3O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S4O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S5O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S6O0
namespace FifthStrict.CloudRoute.Crop.P256L9061S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0023 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0023 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L9061S7O0
