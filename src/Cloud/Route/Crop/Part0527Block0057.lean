import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L5013S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,5,4,6,1,2,0] [0],.corner [1,72057594037927936,8,11,4,12,0,9,2,10,1,2,0,3,1,1,4,1,0,2,3,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,2,1,11,5,4,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,11,5,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,3,-5,4305441243766194,1,-1,16506554754733027,-3,10611356628042660,0,-7,12916323731298582,-2,290043747833166051]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5013S1O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,4,12,0,9,2,10,1,2,0,3,1,1,4,1,0,2,3,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,5,6,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,1,11,5,6,2,0,3,1,1,9,1,0,0] [6,0,0],.corner [1,72057594037927936,8,0,9,2,7,1,11,5,6,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,6,0,9,2,1,11,5,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,6,0,9,2,1,11,4,5,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,1,11,4,5,6,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,5,6,1,5,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,11,5,6,1,6,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,5,6,1,4,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,5,6,1,3,0] [0]],[0,1,0,0,1,-3,13264195785053325,0,-1,15327515129394953,-3,12379916066049770,-5,4305441243766194,0,-1,16506554754733027,-3,10611356628042660,1,-7,12916323731298582,0,1,0,0,2,3,4,3,-6,-19037877553598949,5,3,-6,-19037877553598949,-4,-12918559768513574,6,-4,-12238635570170754,-4,-13598483966856393,-2,293580866709180271,7,8,9,-4,-13598483966856393,-2,293580866709180271,-9,538180155470774,10,-9,1076360310941548,-3,13264195785053325,0,-1,15327515129394953,-3,12379916066049770,-5,4305441243766194,0,-1,16506554754733027,-3,10611356628042660,1,-7,12916323731298582,-2,290043747833166051]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5013S2O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,5,6,2,0,3,1,1,9,1,0,0] [0],.land 527 5013 3 0,.corner [1,72057594037927936,6,0,9,2,1,5,6,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,16452290030795420,-5,2390593548441402]⟩
def localLedger : Ledger := fun key => if key = (527,5013,3,0) then some [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2390593548441402,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16452290030795420),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S3O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,5,6,2,0,3,1,1,2,1,0,0] [0],.land 527 5013 4 0],[0,1,0,-7,14968916723386277,-5,1890932500439543]⟩
def localLedger : Ledger := fun key => if key = (527,5013,4,0) then some [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(1890932500439543,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,14968916723386277),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S4O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,11,5,0] [0],.land 527 5013 5 0,.corner [1,72057594037927936,5,0,9,2,1,5,0] [0]],[0,1,2,-7,15068500318346694,-5,3067460072853215]⟩
def localLedger : Ledger := fun key => if key = (527,5013,5,0) then some [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(3067460072853215,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15068500318346694),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S5O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,5,6,2,0,3,1,1,9,1,0,0] [0],.land 527 5013 6 0],[0,1,0,-7,16470210033856712,-5,1352178766520227]⟩
def localLedger : Ledger := fun key => if key = (527,5013,6,0) then some [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1352178766520227,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16470210033856712),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S6O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,5,2,0,3,1,1,9,1,0,0] [0],.land 527 5013 7 0,.corner [1,72057594037927936,6,0,9,2,1,5,6,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,17187742261463829,-5,1352256588721788]⟩
def localLedger : Ledger := fun key => if key = (527,5013,7,0) then some [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1352256588721788,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17187742261463829),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S7O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,4,12,0,9,2,10,1,2,0,3,1,1,4,1,0,2,3,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,11,5,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,11,5,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,5,4,6,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,1,5,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-5,4305441243766194,0,-1,16506554754733027,-3,10611356628042660,3,-7,12916323731298582,0,1,2,-5,4305441243766194,0,-1,16506554754733027,-3,10611356628042660,4,-7,12916323731298582,-2,290043747833166051]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5013S8O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,11,5,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,2,1,5,4,0] [0],.corner [1,72057594037927936,6,0,2,1,8,5,4,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,12916323731298582,0,2,-7,12916323731298582,-2,304192223337222931]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5013S9O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,5,2,0,3,1,1,9,1,0,0] [0],.land 527 5013 10 0,.corner [1,72057594037927936,5,0,9,2,1,5,0] [0]],[0,1,2,-7,16528614875552274,-5,1885991511216362]⟩
def localLedger : Ledger := fun key => if key = (527,5013,10,0) then some [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S10O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,5,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,1,5,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,1,8,5,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-7,12916323731298582,0,2,-7,12916323731298582,-2,304192223337222931]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L5013S11O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,5,6,2,0,3,1,1,2,1,0,0] [0],.land 527 5013 20 0,.corner [1,72057594037927936,7,0,2,1,11,8,5,6,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,16460137823362090,-5,314751894213311]⟩
def localLedger : Ledger := fun key => if key = (527,5013,20,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(314751894213311,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16460137823362090),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S20O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,8,5,0] [0],.land 527 5013 21 0,.corner [1,72057594037927936,5,0,2,1,8,5,0] [0]],[0,1,2,-7,16882946565018738,-5,314779996674986]⟩
def localLedger : Ledger := fun key => if key = (527,5013,21,0) then some [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(314779996674986,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16882946565018738),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S21O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,8,5,2,0,3,1,1,2,1,0,0] [0],.land 527 5013 24 0],[0,1,-5,304447658265887]⟩
def localLedger : Ledger := fun key => if key = (527,5013,24,0) then some [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(304447658265887,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S24O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,8,5,0] [0],.land 527 5013 25 0],[0,1,-5,887000159569277]⟩
def localLedger : Ledger := fun key => if key = (527,5013,25,0) then some [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(887000159569277,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S25O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,8,5,2,0,3,1,1,9,1,0,0] [0],.land 527 5013 26 0,.corner [1,72057594037927936,6,0,9,2,1,8,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,17219025345339455,-5,101013938202069]⟩
def localLedger : Ledger := fun key => if key = (527,5013,26,0) then some [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(101013938202069,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17219025345339455),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L5013S26O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0057 : List (Ledger × CropRoute.Packet × Box) := [(P527L5013S1O0.localLedger,P527L5013S1O0.packet,P527L5013S1O0.box),(P527L5013S2O0.localLedger,P527L5013S2O0.packet,P527L5013S2O0.box),(P527L5013S3O0.localLedger,P527L5013S3O0.packet,P527L5013S3O0.box),(P527L5013S4O0.localLedger,P527L5013S4O0.packet,P527L5013S4O0.box),(P527L5013S5O0.localLedger,P527L5013S5O0.packet,P527L5013S5O0.box),(P527L5013S6O0.localLedger,P527L5013S6O0.packet,P527L5013S6O0.box),(P527L5013S7O0.localLedger,P527L5013S7O0.packet,P527L5013S7O0.box),(P527L5013S8O0.localLedger,P527L5013S8O0.packet,P527L5013S8O0.box),(P527L5013S9O0.localLedger,P527L5013S9O0.packet,P527L5013S9O0.box),(P527L5013S10O0.localLedger,P527L5013S10O0.packet,P527L5013S10O0.box),(P527L5013S11O0.localLedger,P527L5013S11O0.packet,P527L5013S11O0.box),(P527L5013S20O0.localLedger,P527L5013S20O0.packet,P527L5013S20O0.box),(P527L5013S21O0.localLedger,P527L5013S21O0.packet,P527L5013S21O0.box),(P527L5013S24O0.localLedger,P527L5013S24O0.packet,P527L5013S24O0.box),(P527L5013S25O0.localLedger,P527L5013S25O0.packet,P527L5013S25O0.box),(P527L5013S26O0.localLedger,P527L5013S26O0.packet,P527L5013S26O0.box)]
private theorem batchOK_Part0527Block0057 : CropRoute.batchPackets batchRows_Part0527Block0057 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L5013S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S1O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S2O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S3O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S4O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S5O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S6O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S7O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S8O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S9O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S10O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S11O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S20O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S21O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S24O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S25O0
namespace FifthStrict.CloudRoute.Crop.P527L5013S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0057 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0057 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L5013S26O0
