import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L8897S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,13639250019793664,5,0,2,10,1,4,0,53030125445904128,6,10,1,11,4,0,2,0,5388218572230144,6,2,10,1,12,4,0,0] [0],.corner [1,72057594037927936,7,0,2,5,10,1,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,5,10,1,4,0] [0],.corner [3,13985288127349760,6,10,1,4,0,2,5,0,52708670058774528,6,10,1,11,4,0,2,0,5363635851803648,6,2,10,1,12,4,0,0] [0],.corner [4,3417373867996160,6,1,4,0,2,5,10,0,52749749577182208,6,10,1,11,4,0,2,0,5367484507064064,6,2,10,1,12,4,0,0,10522986085685504,5,0,5,10,1,4,0] [4,0,6,0,2,9,1,0,10,0,0,0,0]],[0,1,2,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,3,-6,-14958332363542032,4,-2,40676867074163531]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S9O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,14077829482527232,6,10,1,4,0,2,5,0,52624467873007872,6,10,1,11,4,0,2,0,5355296682392832,6,2,10,1,12,4,0,0] [4,0,0],.corner [1,72057594037927936,7,0,2,5,6,10,1,4,0] [0],.corner [2,24858558795755008,6,10,1,4,0,2,5,0,47199035242172928,6,10,1,11,4,0,2,0] [0],.corner [1,72057594037927936,6,0,2,5,10,1,4,0] [0]],[0,1,-6,-12238635570170754,2,3,-6,-12238635570170754,-2,37139748198149311]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S10O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,7,4,0] [0],.land 0 8897 12 0],[0,1,-5,-10389583123530038]⟩
def localLedger : Ledger := fun key => if key = (0,8897,12,0) then some [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10389583123530038,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8897S12O0
namespace FifthStrict.CloudRoute.Crop.P0L8937S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,2,10,1,7,8,12,2,1,5,1,1,2,1,0,0] [0],.land 0 8937 0 0,.corner [1,72057594037927936,7,0,5,2,10,1,7,8,2,0,3,1,1,5,1,0,0] [0]],[0,1,2,-7,-10694288027406641,-6,-13247596990672911,0,-4,-8701803318537565]⟩
def localLedger : Ledger := fun key => if key = (0,8937,0,0) then some [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-10878787173485114,-8701803318537565),(-12916323731298583,-11839963420357035),(-13247596990672911,-10878787173485114),(-12916323731298583,-10694288027406641),(-2719696793371279,0),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8937S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8978S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,10,1,4,12,2,0,3,1,1,5,1,0,0] [0],.land 0 8978 0 0],[0,1,-7,-15411387820728055]⟩
def localLedger : Ledger := fun key => if key = (0,8978,0,0) then some [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15411387820728055,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8978S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8978S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-12378143575827809),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,10,1,12,2,0,3,1,1,5,1,0,0] [0],.land 0 8978 1 0],[0,1,-7,-16094862747089086]⟩
def localLedger : Ledger := fun key => if key = (0,8978,1,0) then some [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-12378143575827809),(-10878787173485114,-8159090380113836),(-16094862747089086,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8978S1O0
namespace FifthStrict.CloudRoute.Crop.P0L9360S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,2,10,1,7,8,2,0,3,1,1,5,1,0,0] [0],.land 0 9360 2 0,.corner [3,23409203206656,5,0,2,10,1,4,0,34099266862943744,6,4,0,9,2,10,1,0,37934917971777536,5,0,2,1,11,4,0] [0]],[0,1,2,-7,-5061367198628600,-5,-11509317782626777]⟩
def localLedger : Ledger := fun key => if key = (0,9360,2,0) then some [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-11509317782626777,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-5061367198628600),(-1359848396685640,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9360S2O0
namespace FifthStrict.CloudRoute.Crop.P0L9360S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,5,6,1,11,4,2,0,3,1,1,2,1,0,0] [0],.land 0 9360 4 0,.corner [3,23409203206656,5,0,2,10,1,4,0,34099266862943744,6,4,0,9,2,10,1,0,37934917971777536,5,0,2,1,11,4,0] [0]],[0,1,-7,-16507507044530743,2,-5,-9272520360020225]⟩
def localLedger : Ledger := fun key => if key = (0,9360,4,0) then some [(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-9272520360020225),(-10878787173485114,-5439393586742557),(-16507507044530743,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9360S4O0
namespace FifthStrict.CloudRoute.Crop.P0L9363S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-13992684042240132),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,2,10,1,11,2,0,3,1,1,8,1,0,0] [0],.land 0 9363 1 0,.corner [1,72057594037927936,7,0,8,5,2,10,1,11,2,0,4,1,1,8,1,0,0] [0]],[0,1,-6,-18228980259919411,2,-4,-14408269010094476]⟩
def localLedger : Ledger := fun key => if key = (0,9363,1,0) then some [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-14408269010094476),(-15069044353181680,-13992684042240132),(-18228980259919411,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9363S1O0
namespace FifthStrict.CloudRoute.Crop.P0L9363S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,3,0,2,1,0] [0],.corner [1,72057594037927936,8,0,8,5,2,10,1,11,4,2,0,4,1,1,8,1,0,0] [0],.land 0 9363 2 0],[0,1,2,-6,-18668237588567097,-5,-14583513078794718]⟩
def localLedger : Ledger := fun key => if key = (0,9363,2,0) then some [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-14583513078794718,-12916323731298583),(-18668237588567097,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9363S2O0
namespace FifthStrict.CloudRoute.Crop.P0L9363S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,5,6,1,0] [0],.land 0 9363 4 0],[0,1,-7,-16867436167902074]⟩
def localLedger : Ledger := fun key => if key = (0,9363,4,0) then some [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-16867436167902074,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9363S4O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,2,1,0] [0],.corner [1,72057594037927936,8,0,8,5,2,10,1,11,4,2,0,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,8,0,5,2,6,10,1,11,4,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,5,2,10,1,4,2,0,3,1,1,5,1,0,0] [0],.land 0 9364 0 0,.corner [1,72057594037927936,7,0,5,2,10,1,11,4,2,0,3,1,1,5,1,0,0] [0],.corner [1,72057594037927936,6,0,5,2,10,1,12,2,2,5,1,1,10,1,0,0] [0]],[0,1,2,3,4,-9,-3651770779451131,5,-8,-1248057704863242,-7,-16491291203568448,-6,-17868614467528210,-5,-13790774340290215,6,-4,-14923446940396463]⟩
def localLedger : Ledger := fun key => if key = (0,9364,0,0) then some [(60131020892241743,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,7958517471031995),(-16318180760227671,-14923446940396463),(-13790774340290215,-12916323731298583),(-17868614467528210,-16318180760227671),(-16491291203568448,-15069044353181680),(-2719696793371279,-1248057704863242),(-3651770779451131,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9364S0O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32615814649379584,5,0,2,1,11,4,0,39441779388548352,5,0,5,2,10,1,0] [2,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L9364S1O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,2,1,0] [0],.corner [1,72057594037927936,9,0,8,5,2,10,1,11,7,4,2,2,7,1,1,2,1,2,2,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,8,0,8,5,2,10,1,11,4,2,0,4,1,1,8,1,0,0] [0],.land 0 9364 3 0,.corner [1,72057594037927936,8,0,8,5,2,10,1,11,7,2,3,7,1,1,10,1,0,0] [0]],[0,1,2,3,-7,-16496727949038610,-6,-17474575440867145,-5,-14051344688394528,4,-4,-11554872593577554]⟩
def localLedger : Ledger := fun key => if key = (0,9364,3,0) then some [(58951981266903670,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13598483966856393,-11554872593577554),(-14051344688394528,-12916323731298583),(-17474575440867145,-16318180760227671),(-16496727949038610,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9364S3O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,6,1,11,1,3,0] [0],.land 0 9364 5 0],[0,1,-7,-17040249733955416]⟩
def localLedger : Ledger := fun key => if key = (0,9364,5,0) then some [(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-17040249733955416,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9364S5O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,2,1,0] [0],.corner [1,72057594037927936,8,0,5,2,6,10,1,11,4,2,3,7,1,1,10,1,0,0] [0],.land 0 9364 6 0],[0,1,2,-7,-17014855196664569,-5,-14814335890352353]⟩
def localLedger : Ledger := fun key => if key = (0,9364,6,0) then some [(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-14814335890352353,-12916323731298583),(-16318180760227671,-13598483966856393),(-17014855196664569,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L9364S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0022 : List (Ledger × CropRoute.Packet × Box) := [(P0L8897S9O0.localLedger,P0L8897S9O0.packet,P0L8897S9O0.box),(P0L8897S10O0.localLedger,P0L8897S10O0.packet,P0L8897S10O0.box),(P0L8897S12O0.localLedger,P0L8897S12O0.packet,P0L8897S12O0.box),(P0L8937S0O0.localLedger,P0L8937S0O0.packet,P0L8937S0O0.box),(P0L8978S0O0.localLedger,P0L8978S0O0.packet,P0L8978S0O0.box),(P0L8978S1O0.localLedger,P0L8978S1O0.packet,P0L8978S1O0.box),(P0L9360S2O0.localLedger,P0L9360S2O0.packet,P0L9360S2O0.box),(P0L9360S4O0.localLedger,P0L9360S4O0.packet,P0L9360S4O0.box),(P0L9363S1O0.localLedger,P0L9363S1O0.packet,P0L9363S1O0.box),(P0L9363S2O0.localLedger,P0L9363S2O0.packet,P0L9363S2O0.box),(P0L9363S4O0.localLedger,P0L9363S4O0.packet,P0L9363S4O0.box),(P0L9364S0O0.localLedger,P0L9364S0O0.packet,P0L9364S0O0.box),(P0L9364S1O0.localLedger,P0L9364S1O0.packet,P0L9364S1O0.box),(P0L9364S3O0.localLedger,P0L9364S3O0.packet,P0L9364S3O0.box),(P0L9364S5O0.localLedger,P0L9364S5O0.packet,P0L9364S5O0.box),(P0L9364S6O0.localLedger,P0L9364S6O0.packet,P0L9364S6O0.box)]
private theorem batchOK_Part0000Block0022 : CropRoute.batchPackets batchRows_Part0000Block0022 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L8897S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S9O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S10O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S12O0
namespace FifthStrict.CloudRoute.Crop.P0L8937S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8937S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8978S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8978S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8978S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8978S1O0
namespace FifthStrict.CloudRoute.Crop.P0L9360S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9360S2O0
namespace FifthStrict.CloudRoute.Crop.P0L9360S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9360S4O0
namespace FifthStrict.CloudRoute.Crop.P0L9363S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9363S1O0
namespace FifthStrict.CloudRoute.Crop.P0L9363S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9363S2O0
namespace FifthStrict.CloudRoute.Crop.P0L9363S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9363S4O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9364S0O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9364S1O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9364S3O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9364S5O0
namespace FifthStrict.CloudRoute.Crop.P0L9364S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0022 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0022 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L9364S6O0
