import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P0L6023S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32127366202408960,5,4,9,2,10,1,0,39930227835518976,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,4,9,2,10,1,0] [0],.corner [1,72057594037927936,5,4,9,5,1,11,0] [0],.corner [1,72057594037927936,6,4,9,5,1,11,7,1,1,0] [0],.corner [1,72057594037927936,7,4,9,2,5,6,1,11,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,4,9,2,5,1,11,7,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,4,9,2,5,1,0] [0],.corner [2,16464383320093440,5,4,9,2,10,1,0,55593210717834496,4,4,9,5,1,0] [2,6,0,9,0,4,0,10,0,5,0,0,0]],[0,0,1,0,0,0,0,0,2,3,-7,-13992684042240132,0,-5,-10494513031680099,-4,-20737688049455998,-9,-2287265660750792,0,0,4,5,-7,-13992684042240132,0,-5,-10494513031680099,-4,-20737688049455998,-9,-2287265660750792,-6,-17678029156913310,0,-5,-10225422953944712,-4,-21077650148627408,-1,63078619955586927,0,-5,-9687242798473938,-9,-2421810699618486,-3,5305678314021330,-1,62489100142917890,-9,-2690900777353873,0,0,1,0,0,0,0,0,2,5,-7,-13992684042240132,0,-5,-10494513031680099,-4,-20737688049455998,-9,-2287265660750792,6,-6,-17678029156913310,0,-5,-10225422953944712,-4,-21077650148627408,-1,63078619955586927,0,-5,-9687242798473938,-9,-2421810699618486,-3,5305678314021330,-1,62489100142917890,-9,-2690900777353873,-2,37139748198149311,0,7,-9,-2690900777353873,6,-2,40676867074163531,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L6023S4O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,8,5,6,10,1,2,0,3,1,1,8,1,0,0] [0],.land 0 6032 0 0],[0,1,-7,-14389002971176556]⟩
def localLedger : Ledger := fun key => if key = (0,6032,0,0) then some [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14389002971176556,-12916323731298583),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6032S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,8,5,6,10,1,2,0,3,1,1,8,1,0,0] [0],.land 0 6032 1 0],[0,1,-7,-14697880009747956]⟩
def localLedger : Ledger := fun key => if key = (0,6032,1,0) then some [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14697880009747956,-12916323731298583),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6032S1O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,5,6,10,1,2,0,3,1,1,9,1,0,0] [0],.land 0 6032 2 0],[0,1,-7,-14879799493959870]⟩
def localLedger : Ledger := fun key => if key = (0,6032,2,0) then some [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14879799493959870,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6032S2O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,8,5,10,1,4,0] [2,0,0],.corner [2,31867876843981568,6,1,4,0,9,2,10,2,0,3,1,1,4,1,0,0,40189717193946368,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,8,5,10,1,11,4,0] [0],.corner [1,72057594037927936,6,4,8,5,10,1,11,1,1,0] [0],.corner [2,50116746154935552,6,8,5,10,1,11,4,0,21940847882992384,5,4,8,5,10,1,0] [6,0,0],.corner [1,72057594037927936,4,8,5,1,4,0] [0],.land 0 6032 3 0],[0,1,1,1,2,1,1,1,3,1,4,-4,-21077650148627408,-7,-14138666242577510,-1,63373379861921445,1,-5,-10225422953944712,-9,-2287265660750792,-1,63078619955586927,1,-5,-9687242798473938,-6,-20397725950284588,-9,-2421810699618486,-1,62489100142917890,-9,-2690900777353873,-3,5305678314021330,5,-2,37139748198149311,5,-2,38908307636156421,6,-7,-13208288131973340]⟩
def localLedger : Ledger := fun key => if key = (0,6032,3,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-13208288131973340,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6032S3O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,2,5,10,1,2,1,4,1,1,2,1,0,0] [0],.land 0 6032 4 0,.corner [2,31867876843981568,6,1,4,0,9,2,10,2,0,3,1,1,4,1,0,0,40189717193946368,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0] [0]],[0,1,-7,-14232240234195163,2,-5,-9144335664834274]⟩
def localLedger : Ledger := fun key => if key = (0,6032,4,0) then some [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-9144335664834274),(-19037877553598949,-16318180760227671),(-14232240234195163,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6032S4O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 6084 2 0,.corner [1,72057594037927936,6,0,9,5,6,1,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,-10885779642410553]⟩
def localLedger : Ledger := fun key => if key = (0,6084,2,0) then some [(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10885779642410553),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6084S2O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,1,4,0] [0],.land 0 6084 3 0,.corner [1,72057594037927936,6,0,9,8,5,1,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-17169323619851794,2,-5,-11146912039748362]⟩
def localLedger : Ledger := fun key => if key = (0,6084,3,0) then some [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11146912039748362),(-19037877553598949,-16318180760227671),(-17169323619851794,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6084S3O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 6084 7 0,.corner [1,72057594037927936,7,0,9,2,5,6,1,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-5,-11049349660300709]⟩
def localLedger : Ledger := fun key => if key = (0,6084,7,0) then some [(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11049349660300709),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6084S7O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,6,1,12,4,2,0,4,1,1,9,1,0,0] [0],.land 0 6084 8 0,.corner [1,72057594037927936,7,0,9,2,5,6,1,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-16498063896832073,2,-5,-11421888142052737]⟩
def localLedger : Ledger := fun key => if key = (0,6084,8,0) then some [(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11421888142052737),(-16318180760227671,-13598483966856393),(-16498063896832073,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6084S8O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [3,46362037188810496,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0,19038460939304448,6,4,0,9,2,10,1,2,0,3,1,1,0,1,0,0,6657095909812992,6,12,0,9,2,10,1,0] [0],.corner [1,72057594037927936,6,0,9,2,5,1,12,1,4,0] [0],.corner [1,72057594037927936,6,9,2,5,1,12,0,2,0,3,1,1,2,1,0,0] [0],.land 0 6084 9 0,.corner [1,72057594037927936,6,0,9,2,5,1,12,2,1,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,5,6,1,12,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,5,1,4,1,4,0] [0]],[0,1,2,3,4,-9,-2312067344186690,-8,-4323296394992853,-7,-15946416177035610,5,-6,-14792084505313440,6,-5,-12170358297660039,-4,-17821064381798522]⟩
def localLedger : Ledger := fun key => if key = (0,6084,9,0) then some [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-17821064381798522,-16318180760227671),(-12916323731298583,-12170358297660039),(-16318180760227671,-14792084505313440),(-15946416177035610,-15069044353181680),(-4323296394992853,-2719696793371279),(-3229080932824647,-2312067344186690)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6084S9O0
namespace FifthStrict.CloudRoute.Crop.P0L6094S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,0,9,2,10,1,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,6,8,5,10,1,4,0,2,0,3,1,1,5,1,0,0] [0],.corner [2,24592649356313600,6,5,1,11,4,0,8,0,47464944681614336,6,4,0,9,2,10,1,0] [0],.corner [1,72057594037927936,5,8,5,1,4,0,0] [0]],[0,0,0,1,0,0,0,0,2,-3,6189958033024885,-1,60131020892241743,-9,-2421810699618486,-3,5305678314021330,-7,-15069044353181680,-9,-2690900777353873,-9,-3229080932824647,-1,58951981266903670,3,-2,38908307636156421]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P0L6094S1O0
namespace FifthStrict.CloudRoute.Crop.P0L6094S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 0 6094 3 0,.corner [1,72057594037927936,8,8,9,5,2,10,1,7,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-7,-9955761819776573]⟩
def localLedger : Ledger := fun key => if key = (0,6094,3,0) then some [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-9955761819776573),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6094S3O0
namespace FifthStrict.CloudRoute.Crop.P0L6101S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,5,2,1,7,12,0,2,0,3,1,1,5,1,0,0] [0],.land 0 6101 0 0],[0,1,-5,-12671717743153373]⟩
def localLedger : Ledger := fun key => if key = (0,6101,0,0) then some [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12671717743153373,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6101S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6123S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,6,10,1,4,2,0,3,1,1,9,1,0,0] [0],.land 0 6123 0 0],[0,1,-7,-16165483512701897]⟩
def localLedger : Ledger := fun key => if key = (0,6123,0,0) then some [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6123S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6123S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,10,1,0] [0],.land 0 6123 2 0],[0,1,-7,-16288343151688445]⟩
def localLedger : Ledger := fun key => if key = (0,6123,2,0) then some [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288343151688445,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)] else (none)
end FifthStrict.CloudRoute.Crop.P0L6123S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0000Block0008 : List (Ledger × CropRoute.Packet × Box) := [(P0L6023S4O0.localLedger,P0L6023S4O0.packet,P0L6023S4O0.box),(P0L6032S0O0.localLedger,P0L6032S0O0.packet,P0L6032S0O0.box),(P0L6032S1O0.localLedger,P0L6032S1O0.packet,P0L6032S1O0.box),(P0L6032S2O0.localLedger,P0L6032S2O0.packet,P0L6032S2O0.box),(P0L6032S3O0.localLedger,P0L6032S3O0.packet,P0L6032S3O0.box),(P0L6032S4O0.localLedger,P0L6032S4O0.packet,P0L6032S4O0.box),(P0L6084S2O0.localLedger,P0L6084S2O0.packet,P0L6084S2O0.box),(P0L6084S3O0.localLedger,P0L6084S3O0.packet,P0L6084S3O0.box),(P0L6084S7O0.localLedger,P0L6084S7O0.packet,P0L6084S7O0.box),(P0L6084S8O0.localLedger,P0L6084S8O0.packet,P0L6084S8O0.box),(P0L6084S9O0.localLedger,P0L6084S9O0.packet,P0L6084S9O0.box),(P0L6094S1O0.localLedger,P0L6094S1O0.packet,P0L6094S1O0.box),(P0L6094S3O0.localLedger,P0L6094S3O0.packet,P0L6094S3O0.box),(P0L6101S0O0.localLedger,P0L6101S0O0.packet,P0L6101S0O0.box),(P0L6123S0O0.localLedger,P0L6123S0O0.packet,P0L6123S0O0.box),(P0L6123S2O0.localLedger,P0L6123S2O0.packet,P0L6123S2O0.box)]
private theorem batchOK_Part0000Block0008 : CropRoute.batchPackets batchRows_Part0000Block0008 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P0L6023S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6023S4O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6032S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6032S1O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6032S2O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6032S3O0
namespace FifthStrict.CloudRoute.Crop.P0L6032S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6032S4O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6084S2O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6084S3O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6084S7O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6084S8O0
namespace FifthStrict.CloudRoute.Crop.P0L6084S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6084S9O0
namespace FifthStrict.CloudRoute.Crop.P0L6094S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6094S1O0
namespace FifthStrict.CloudRoute.Crop.P0L6094S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6094S3O0
namespace FifthStrict.CloudRoute.Crop.P0L6101S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6101S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6123S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6123S0O0
namespace FifthStrict.CloudRoute.Crop.P0L6123S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0000Block0008 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0000Block0008 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P0L6123S2O0
