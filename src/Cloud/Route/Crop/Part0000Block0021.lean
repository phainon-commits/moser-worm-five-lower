import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L8626S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,5,6,10,1,11,4,2,0,4,1,1,2,1,0,0] [0],.land 0 8626 0 0,.corner [1,72057594037927936,7,0,2,5,10,1,11,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,4,0,9,2,10,1,0] [0]],[0,1,2,-8,-836672253589427,-7,-13879795733116552,3,-5,-9953344287496600]⟩
def localLedger : Ledger := fun key => if key = (0,8626,0,0) then some [(60131020892241743,61310060517579817),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9953344287496600),(-13598483966856393,-12238635570170754),(-13879795733116552,-12916323731298583),(-2719696793371279,-836672253589427),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8626S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,10,1,11,4,2,0,3,1,1,5,1,0,0] [0],.land 0 8627 0 0],[0,1,-7,-14646420078965769]⟩
def localLedger : Ledger := fun key => if key = (0,8627,0,0) then some [(60131020892241743,61310060517579817),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-14646420078965769,-12916323731298583),(-2719696793371279,0),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8627S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,10,1,4,2,0,3,1,1,2,1,0,0] [0],.land 0 8627 1 0,.corner [1,72057594037927936,7,0,2,5,10,1,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,5,1,4,0] [0],.corner [1,72057594037927936,6,4,0,9,2,10,1,0] [0]],[0,1,2,-8,-405071764884211,-7,-13989081883114176,3,-6,-11774418391668253,4,-5,-9854957569173154]⟩
def localLedger : Ledger := fun key => if key = (0,8627,1,0) then some [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9854957569173154),(-13598483966856393,-11774418391668253),(-13989081883114176,-12916323731298583),(-2719696793371279,-405071764884211),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8627S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 8627 2 0,.corner [1,72057594037927936,7,0,5,2,10,1,7,4,1,5,0] [0]],[0,1,-7,-10964790794273141]⟩
def localLedger : Ledger := fun key => if key = (0,8627,2,0) then some [(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10964790794273141),(-2719696793371279,0),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8627S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 8627 3 0,.corner [1,72057594037927936,7,0,5,2,10,1,7,4,2,0,3,1,1,5,1,0,0] [0]],[0,1,-7,-11035852552361465]⟩
def localLedger : Ledger := fun key => if key = (0,8627,3,0) then some [(58951981266903670,61310060517579817),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11035852552361465),(-2719696793371279,0),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8627S3O0
namespace FifthStrict.CloudRoute.Crop.P0L8651S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,6,10,1,12,4,2,1,5,1,1,6,1,0,0] [0],.land 0 8651 0 0],[0,1,-7,-17024589457043153]⟩
def localLedger : Ledger := fun key => if key = (0,8651,0,0) then some [(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024589457043153,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8651S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8651S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,0,2,6,1,0] [0],.land 0 8651 2 0],[0,1,-7,-17029530446266333]⟩
def localLedger : Ledger := fun key => if key = (0,8651,2,0) then some [(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17029530446266333,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8651S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(65436699206263074,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-1019886297514230),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,10,1,4,0] [0],.corner [1,72057594037927936,6,0,5,2,10,1,4,0] [0],.land 0 8897 0 0],[0,1,2,-9,-3135574675345389,-7,-14102117189729592,0,-5,-9951473672355376]⟩
def localLedger : Ledger := fun key => if key = (0,8897,0,0) then some [(65436699206263074,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9951473672355376),(-17678029156913310,-16318180760227671),(-14102117189729592,-12916323731298583),(-1359848396685640,-1019886297514230),(-3135574675345389,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8897S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,5,10,1,4,0] [0],.land 0 8897 1 0],[0,1,-7,-13922792499478984,0,-5,-8641079663465862]⟩
def localLedger : Ledger := fun key => if key = (0,8897,1,0) then some [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8641079663465862),(-19037877553598949,-16318180760227671),(-13922792499478984,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8897S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,22543355539400960,6,5,10,1,4,0,8,0,49514238498526976,6,10,1,11,4,0,2,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,13639250019793664,5,0,2,10,1,4,0,53030125445904128,6,10,1,11,4,0,2,0,5388218572230144,6,2,10,1,12,4,0,0] [0],.corner [3,53245340956190464,6,10,1,11,4,0,2,0,5450850698340608,6,2,10,1,12,4,0,0,13361402383396864,5,0,5,10,1,4,0] [6,0,0],.corner [1,72057594037927936,6,0,8,5,10,1,4,1,3,0] [0],.corner [3,13612844462811648,5,0,5,10,1,4,0,53002173755714816,6,10,1,11,4,0,2,0,5442575819401472,6,2,10,1,12,4,0,0] [0],.corner [1,72057594037927936,5,0,5,10,1,4,0] [0],.corner [1,72057594037927936,6,0,5,10,1,7,4,0] [0],.corner [3,53536985166388992,6,10,1,11,4,0,2,0,5407394034150656,6,2,10,1,12,4,0,0,13113214837388288,5,0,5,10,1,4,0] [4,0,0]],[0,0,1,-1,65436699206263074,2,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,0,0,0,3,4,5,-7,-13992684042240132,4,5,-7,-13992684042240132,-4,-17848010206499015,-4,-18017991256084720,-4,-18357953355256130,0,-8,-1189867347099935,-1,65436699206263074,4,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,-6,-17678029156913310,6,0,0,5,-1,65436699206263074,4,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,-6,-17678029156913310,-2,37139748198149311]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S3O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,23317864452049408,6,5,10,1,4,0,8,0,48739729585878528,6,10,1,11,4,0,2,0] [0],.corner [3,13639250019793664,5,0,2,10,1,4,0,53030125445904128,6,10,1,11,4,0,2,0,5388218572230144,6,2,10,1,12,4,0,0] [0],.corner [3,52999329109374208,6,10,1,11,4,0,2,0,5383367452123904,6,2,10,1,12,4,0,0,13674897476429824,5,0,5,10,1,4,0] [6,0,2,0,0],.corner [3,53254917237749248,6,10,1,11,4,0,2,0,5395120837530880,6,2,10,1,12,4,0,0,13407555962647808,5,0,5,10,1,4,0] [4,0,6,0,0]],[0,1,2,-1,64847179393594037,-6,-17678029156913310,3,-2,40676867074163531]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S4O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,10,1,4,0] [0],.land 0 8897 5 0],[0,1,-7,-14441984758344824,0,-5,-8836447256453075]⟩
def localLedger : Ledger := fun key => if key = (0,8897,5,0) then some [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8836447256453075),(-16318180760227671,-13598483966856393),(-14441984758344824,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8897S5O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,6,10,1,4,0] [0],.land 0 8897 6 0],[0,1,-7,-14183091911029714]⟩
def localLedger : Ledger := fun key => if key = (0,8897,6,0) then some [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-14183091911029714,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L8897S6O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,46668860661583616,6,10,1,11,4,0,2,0,4788627096501504,6,2,10,1,12,4,0,0,20600106279842816,6,0,2,6,10,1,4,0] [4,0,6,0,9,5,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S7O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,13639250019793664,5,0,2,10,1,4,0,53030125445904128,6,10,1,11,4,0,2,0,5388218572230144,6,2,10,1,12,4,0,0] [0],.corner [1,72057594037927936,5,0,5,10,1,4,0] [0],.corner [1,72057594037927936,6,0,5,10,1,7,4,0] [0],.corner [1,72057594037927936,7,0,2,5,10,1,7,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,5,10,1,4,1,3,0] [0]],[0,0,0,0,1,2,-7,-13992684042240132,-4,-18187972305670425,1,2,-7,-13992684042240132,1,2,-7,-13992684042240132,-4,-17848010206499015,-4,-18017991256084720,-4,-18357953355256130,0,-8,-1189867347099935,-1,65436699206263074,1,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,0,0,0,0,1,3,-7,-13992684042240132,-4,-18187972305670425,1,3,-7,-13992684042240132,1,3,-7,-13992684042240132,-4,-17848010206499015,-4,-18017991256084720,-4,-18357953355256130,0,-8,-1189867347099935,-1,65436699206263074,4,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,-6,-14958332363542032,0,2,1,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,0,3,4,-5,-9687242798473938,0,-8,-1019886297514230,-1,64847179393594037,-6,-14958332363542032,-2,37139748198149311]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L8897S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0021 : List (Ledger × CropRoute.Packet × Box) := [(P0L8626S0O0.localLedger,P0L8626S0O0.packet,P0L8626S0O0.box),(P0L8627S0O0.localLedger,P0L8627S0O0.packet,P0L8627S0O0.box),(P0L8627S1O0.localLedger,P0L8627S1O0.packet,P0L8627S1O0.box),(P0L8627S2O0.localLedger,P0L8627S2O0.packet,P0L8627S2O0.box),(P0L8627S3O0.localLedger,P0L8627S3O0.packet,P0L8627S3O0.box),(P0L8651S0O0.localLedger,P0L8651S0O0.packet,P0L8651S0O0.box),(P0L8651S2O0.localLedger,P0L8651S2O0.packet,P0L8651S2O0.box),(P0L8897S0O0.localLedger,P0L8897S0O0.packet,P0L8897S0O0.box),(P0L8897S1O0.localLedger,P0L8897S1O0.packet,P0L8897S1O0.box),(P0L8897S2O0.localLedger,P0L8897S2O0.packet,P0L8897S2O0.box),(P0L8897S3O0.localLedger,P0L8897S3O0.packet,P0L8897S3O0.box),(P0L8897S4O0.localLedger,P0L8897S4O0.packet,P0L8897S4O0.box),(P0L8897S5O0.localLedger,P0L8897S5O0.packet,P0L8897S5O0.box),(P0L8897S6O0.localLedger,P0L8897S6O0.packet,P0L8897S6O0.box),(P0L8897S7O0.localLedger,P0L8897S7O0.packet,P0L8897S7O0.box),(P0L8897S8O0.localLedger,P0L8897S8O0.packet,P0L8897S8O0.box)]
private theorem batchOK_Part0000Block0021 : CropRoute.batchPackets batchRows_Part0000Block0021 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L8626S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8626S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8627S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8627S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8627S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8627S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8627S3O0
namespace FifthStrict.CloudRoute.Crop.P0L8651S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8651S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8651S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8651S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S0O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S1O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S2O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S3O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S4O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S5O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S6O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S7O0
namespace FifthStrict.CloudRoute.Crop.P0L8897S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0021 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0021 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L8897S8O0
