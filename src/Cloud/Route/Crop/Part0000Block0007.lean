import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L5989S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [2,61896376978485248,5,4,9,2,10,1,0,10161217059442688,5,4,2,10,1,12,0] [0],.corner [1,72057594037927936,5,8,5,10,1,4,0] [0],.corner [1,72057594037927936,6,4,8,5,10,1,12,2,1,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,4,8,5,10,1,0] [0],.corner [2,35006992489243648,5,4,8,5,10,1,0,37050601548684288,5,4,2,10,1,12,0] [0]],[0,0,1,0,0,0,0,0,2,3,-5,-11839963420357035,-4,-21077650148627408,-3,6632097892526662,-1,64847179393594037,-9,-3498171010560034,-3,6189958033024885,-6,-20397725950284588,-9,-3767261088295421,-3,5305678314021330,4,-2,37139748198149311,1,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L5989S4O0
namespace FifthStrict.CloudRoute.Crop.P0L5989S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,4,5,10,1,0] [0],.land 0 5989 5 0],[0,1,-7,-16288392150852391]⟩
def localLedger : Ledger := fun key => if key = (0,5989,5,0) then some [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288392150852391,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5989S5O0
namespace FifthStrict.CloudRoute.Crop.P0L5990S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,37613112214201344,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0,19907880521730304,5,4,9,2,10,1,0,14536601301996288,7,11,12,4,9,2,10,1,2,0,4,1,1,12,1,0,0] [4,0,1,0,2,0,0],.land 0 5990 4 0,.corner [1,72057594037927936,5,4,8,2,5,1,0] [0]],[0,1,-7,-15574493067136666,2,-5,-11327925760003219]⟩
def localLedger : Ledger := fun key => if key = (0,5990,4,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11327925760003219),(-19037877553598949,-16318180760227671),(-15574493067136666,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5990S4O0
namespace FifthStrict.CloudRoute.Crop.P0L5990S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,37613112214201344,6,10,1,11,4,9,2,2,0,3,1,1,1,1,0,0,19907880521730304,5,4,9,2,10,1,0,14536601301996288,7,11,12,4,9,2,10,1,2,0,4,1,1,12,1,0,0] [0],.land 0 5990 6 0,.corner [1,72057594037927936,6,4,9,2,10,1,7,1,5,0] [0]],[0,1,2,-7,-10806822533743494,-5,-12226574029648729]⟩
def localLedger : Ledger := fun key => if key = (0,5990,6,0) then some [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12226574029648729,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10806822533743494),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5990S6O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,6,10,1,4,2,1,4,1,1,5,1,0,0] [0],.land 0 5998 2 0],[0,1,-7,-16943858290410879]⟩
def localLedger : Ledger := fun key => if key = (0,5998,2,0) then some [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5998S2O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32246592856089344,5,8,5,10,1,4,0,39811001181838592,6,10,1,12,0,9,2,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L5998S4O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,10,1,0] [0],.land 0 5998 5 0],[0,1,-7,-16288355401479432]⟩
def localLedger : Ledger := fun key => if key = (0,5998,5,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288355401479432,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5998S5O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,6,10,1,4,2,1,5,1,1,2,1,0,0] [0],.land 0 5998 6 0,.corner [1,72057594037927936,7,0,9,2,5,10,1,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-16146167033468150,2,-5,-10962098722559884]⟩
def localLedger : Ledger := fun key => if key = (0,5998,6,0) then some [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5998S6O0
namespace FifthStrict.CloudRoute.Crop.P0L5999S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,8,5,2,10,1,12,4,0,2,0,4,1,1,5,1,0,0] [0],.land 0 5999 0 0,.corner [1,72057594037927936,5,8,5,2,1,12,0] [0],.corner [1,72057594037927936,9,8,5,2,10,1,7,12,4,0,2,0,4,1,1,5,1,0,2,2,5,1,1,4,1,0,0] [0]],[0,1,2,-9,-2172504034326210,3,-7,-13609544447253243,-6,-21015329967487802]⟩
def localLedger : Ledger := fun key => if key = (0,5999,0,0) then some [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-21015329967487802,-19037877553598949),(-15069044353181680,-13609544447253243),(-4079545190056918,-2719696793371279),(-3229080932824647,-2172504034326210)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5999S0O0
namespace FifthStrict.CloudRoute.Crop.P0L5999S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,10,1,12,4,2,0,3,1,1,8,1,0,0] [0],.land 0 5999 3 0],[0,1,-7,-16235640227409105]⟩
def localLedger : Ledger := fun key => if key = (0,5999,3,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5999S3O0
namespace FifthStrict.CloudRoute.Crop.P0L5999S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,6,1,12,4,2,1,5,1,1,2,1,0,0] [0],.land 0 5999 6 0],[0,1,-7,-14695374567203257]⟩
def localLedger : Ledger := fun key => if key = (0,5999,6,0) then some [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-14695374567203257,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L5999S6O0
namespace FifthStrict.CloudRoute.Crop.P0L6000S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,8,5,6,10,1,4,2,0,3,1,1,8,1,0,0] [0],.land 0 6000 0 0],[0,1,-7,-14425807828483309]⟩
def localLedger : Ledger := fun key => if key = (0,6000,0,0) then some [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-20397725950284588,-19037877553598949),(-14425807828483309,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6000S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,8,5,6,1,0] [0],.land 0 6023 0 0],[0,1,-7,-13936812024975003]⟩
def localLedger : Ledger := fun key => if key = (0,6023,0,0) then some [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-13936812024975003,-12916323731298583),(-5439393586742557,-4079545190056918),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6023S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 6023 1 0],[0,1,-7,-14332918384009016]⟩
def localLedger : Ledger := fun key => if key = (0,6023,1,0) then some [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14332918384009016,-12916323731298583),(-5439393586742557,-4079545190056918),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6023S1O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,5,6,1,0] [0],.land 0 6023 2 0],[0,1,-7,-14196189099322048]⟩
def localLedger : Ledger := fun key => if key = (0,6023,2,0) then some [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14196189099322048,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6023S2O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32127366202408960,5,4,9,2,10,1,0,39930227835518976,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,4,9,2,10,1,0] [0],.corner [1,72057594037927936,4,8,5,1,4,0] [6,0,0],.corner [1,72057594037927936,5,4,8,5,1,11,0] [0],.corner [1,72057594037927936,7,4,8,9,5,1,11,7,2,0,3,1,1,8,1,0,0] [0],.corner [1,72057594037927936,4,8,5,1,4,0] [0],.corner [1,72057594037927936,6,4,8,5,1,11,7,1,1,0] [0]],[0,0,1,0,0,0,2,0,0,3,4,-7,-13992684042240132,0,-5,-10494513031680099,-4,-20737688049455998,-9,-2287265660750792,-6,-20397725950284588,0,-5,-10225422953944712,-4,-21077650148627408,-1,63078619955586927,0,-5,-9687242798473938,-9,-2421810699618486,-3,5305678314021330,-1,62489100142917890,-9,-2690900777353873,0,0,1,0,0,0,5,0,0,3,6,-7,-13992684042240132,0,-5,-10494513031680099,-4,-20737688049455998,-9,-2287265660750792,-6,-20397725950284588,0,-5,-10225422953944712,-4,-21077650148627408,-1,63078619955586927,0,-5,-9687242798473938,-9,-2421810699618486,-3,5305678314021330,-1,62489100142917890,-9,-2690900777353873,-2,37139748198149311,5,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L6023S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0007 : List (Ledger × CropRoute.Packet × Box) := [(P0L5989S4O0.localLedger,P0L5989S4O0.packet,P0L5989S4O0.box),(P0L5989S5O0.localLedger,P0L5989S5O0.packet,P0L5989S5O0.box),(P0L5990S4O0.localLedger,P0L5990S4O0.packet,P0L5990S4O0.box),(P0L5990S6O0.localLedger,P0L5990S6O0.packet,P0L5990S6O0.box),(P0L5998S2O0.localLedger,P0L5998S2O0.packet,P0L5998S2O0.box),(P0L5998S4O0.localLedger,P0L5998S4O0.packet,P0L5998S4O0.box),(P0L5998S5O0.localLedger,P0L5998S5O0.packet,P0L5998S5O0.box),(P0L5998S6O0.localLedger,P0L5998S6O0.packet,P0L5998S6O0.box),(P0L5999S0O0.localLedger,P0L5999S0O0.packet,P0L5999S0O0.box),(P0L5999S3O0.localLedger,P0L5999S3O0.packet,P0L5999S3O0.box),(P0L5999S6O0.localLedger,P0L5999S6O0.packet,P0L5999S6O0.box),(P0L6000S0O0.localLedger,P0L6000S0O0.packet,P0L6000S0O0.box),(P0L6023S0O0.localLedger,P0L6023S0O0.packet,P0L6023S0O0.box),(P0L6023S1O0.localLedger,P0L6023S1O0.packet,P0L6023S1O0.box),(P0L6023S2O0.localLedger,P0L6023S2O0.packet,P0L6023S2O0.box),(P0L6023S3O0.localLedger,P0L6023S3O0.packet,P0L6023S3O0.box)]
private theorem batchOK_Part0000Block0007 : CropRoute.batchPackets batchRows_Part0000Block0007 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L5989S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5989S4O0
namespace FifthStrict.CloudRoute.Crop.P0L5989S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5989S5O0
namespace FifthStrict.CloudRoute.Crop.P0L5990S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5990S4O0
namespace FifthStrict.CloudRoute.Crop.P0L5990S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5990S6O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5998S2O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5998S4O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5998S5O0
namespace FifthStrict.CloudRoute.Crop.P0L5998S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5998S6O0
namespace FifthStrict.CloudRoute.Crop.P0L5999S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5999S0O0
namespace FifthStrict.CloudRoute.Crop.P0L5999S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5999S3O0
namespace FifthStrict.CloudRoute.Crop.P0L5999S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L5999S6O0
namespace FifthStrict.CloudRoute.Crop.P0L6000S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6000S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6023S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6023S1O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6023S2O0
namespace FifthStrict.CloudRoute.Crop.P0L6023S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0007 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0007 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6023S3O0
