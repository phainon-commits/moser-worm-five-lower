import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P525L1666S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1666 9 0,.corner [4,29814670798822144,5,9,7,1,11,5,0,34283640228933376,5,9,7,1,5,0,0,231601554326016,5,9,1,8,5,0,0,7727681455846400,5,9,10,1,11,5,0] [0]],[0,1,-7,12704812354943113]⟩
def localLedger : Ledger := fun key => if key = (525,1666,9,0) then some [(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12704812354943113),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1666S9O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,3,1,4,5,0,1,4,0] [0],.corner [4,29814670798822144,5,9,7,1,11,5,0,34283640228933376,5,9,7,1,5,0,0,231601554326016,5,9,1,8,5,0,0,7727681455846400,5,9,10,1,11,5,0] [0],.land 525 1666 12 0,.corner [2,43503211651836160,5,9,7,1,11,5,0,28554382386091776,5,9,1,4,5,0,0] [0]],[0,1,2,-9,-1070564718653079,1,-7,12704616358287330,-7,10357766813458531,3,-5,5612315239186955]⟩
def localLedger : Ledger := fun key => if key = (525,1666,12,0) then some [(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,5612315239186955),(-19037877553598949,-16318180760227671),(10357766813458531,12704616358287330),(-8159090380113836,-5439393586742557),(-1070564718653079,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1666S12O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,0,1,1,0] [0],.land 525 1666 13 0],[0,1,-7,9466073542789563]⟩
def localLedger : Ledger := fun key => if key = (525,1666,13,0) then some [(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(9466073542789563,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1666S13O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [4,32210672906081792,5,9,7,1,11,5,0,32200805629105664,5,9,7,1,5,0,0,3438114204141568,5,9,1,8,5,0,0,4208001298598912,5,9,1,4,5,0,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1666S14O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1666 15 0,.corner [4,29814670798822144,5,9,7,1,11,5,0,34283640228933376,5,9,7,1,5,0,0,231601554326016,5,9,1,8,5,0,0,7727681455846400,5,9,10,1,11,5,0] [0]],[0,1,-7,12687561766930433]⟩
def localLedger : Ledger := fun key => if key = (525,1666,15,0) then some [(9432317002704587,18864634005409174),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12687561766930433),(-8159090380113836,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1666S15O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,11,4,5,6,2,2,6,1,1,11,1,0,0] [0],.land 525 1785 0 0,.corner [1,72057594037927936,7,9,2,1,11,4,5,0,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,8,5,0,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,4,5,0,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-9,-417412348439147,3,-7,10945584563158273,-6,-20486887675275314,4,-4,-17588597215944940]⟩
def localLedger : Ledger := fun key => if key = (525,1785,0,0) then some [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-17588597215944940),(4843621399236968,5381801554707742),(-20486887675275314,-16318180760227671),(8610882487532388,10945584563158273),(-8159090380113836,-5439393586742557),(-2152720621883098,-417412348439147)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,11,5,0] [0],.land 525 1785 1 0,.corner [1,72057594037927936,7,9,2,1,11,4,5,0,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,8,5,0,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,4,5,0,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-9,-621565203291464,3,-7,9499632205484907,-6,-20243163672081128,4,-4,-17712904491995710]⟩
def localLedger : Ledger := fun key => if key = (525,1785,1,0) then some [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-17712904491995710),(4305441243766194,4843621399236968),(-20243163672081128,-16318180760227671),(8610882487532388,9499632205484907),(-8159090380113836,-5439393586742557),(-2152720621883098,-621565203291464)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,11,4,5,2,1,4,1,1,1,1,0,0] [0],.land 525 1785 2 0,.corner [1,72057594037927936,7,9,2,1,11,8,5,12,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,7,9,2,1,11,4,5,12,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,-7,10065621548222739,-6,-19786456876461218,3,-4,-18288973971563508]⟩
def localLedger : Ledger := fun key => if key = (525,1785,2,0) then some [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-18288973971563508),(4843621399236968,5381801554707742),(-19786456876461218,-16318180760227671),(8610882487532388,10065621548222739),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,11,5,0] [0],.land 525 1785 3 0,.corner [1,72057594037927936,7,9,2,1,11,8,5,12,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,11,5,12,2,1,4,1,1,1,1,0,0] [0]],[0,1,2,-7,9551296059258221,-6,-19601405048636475,3,-4,-18473832685036229]⟩
def localLedger : Ledger := fun key => if key = (525,1785,3,0) then some [(16506554754733027,17685594380071100),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-18473832685036229),(4305441243766194,4843621399236968),(-19601405048636475,-16318180760227671),(8610882487532388,9551296059258221),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1785 4 0,.corner [1,72057594037927936,5,9,2,1,5,0,0] [0]],[0,1,-7,11467389630383928]⟩
def localLedger : Ledger := fun key => if key = (525,1785,4,0) then some [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11467389630383928),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1785 5 0,.corner [1,72057594037927936,6,9,2,1,8,5,0,2,2,5,1,1,8,1,0,0] [0]],[0,1,-7,12390998650604175]⟩
def localLedger : Ledger := fun key => if key = (525,1785,5,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12390998650604175),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1785 6 0,.corner [1,72057594037927936,6,9,2,1,11,5,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,-7,11063082396572459]⟩
def localLedger : Ledger := fun key => if key = (525,1785,6,0) then some [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11063082396572459),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S6O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1785 7 0,.corner [1,72057594037927936,6,9,2,1,8,5,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,-7,11796360649628744]⟩
def localLedger : Ledger := fun key => if key = (525,1785,7,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11796360649628744),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S7O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 1785 8 0,.corner [1,72057594037927936,5,9,2,1,8,5,0] [0]],[0,1,-7,12330345611974630]⟩
def localLedger : Ledger := fun key => if key = (525,1785,8,0) then some [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12330345611974630),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1785S8O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,7,1,4,12,0] [0],.land 525 1797 0 0],[0,1,-7,9798445680472969]⟩
def localLedger : Ledger := fun key => if key = (525,1797,0,0) then some [(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(9798445680472969,12916323731298582),(-10878787173485114,-5439393586742557),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1797S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-538180155470775,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,1,4,5,12,2,2,1,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,7,1,4,5,12,2,2,5,1,1,4,1,0,0] [0],.land 525 1797 1 0,.corner [1,72057594037927936,4,9,1,5,2,0] [0],.corner [3,40534710633651456,5,9,1,4,5,12,0,18427155034405120,5,9,7,1,5,12,0,13095728369871360,5,9,7,1,4,5,0] [0]],[0,1,2,-8,-10071386155745773,3,-7,12075841792712370,-7,10877296301864468,4,-4,-18878850406724913]⟩
def localLedger : Ledger := fun key => if key = (525,1797,1,0) then some [(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-18878850406724913),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(10877296301864468,12075841792712370),(-10071386155745773,-5439393586742557),(-538180155470775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1797S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0525Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P525L1666S9O0.localLedger,P525L1666S9O0.packet,P525L1666S9O0.box),(P525L1666S12O0.localLedger,P525L1666S12O0.packet,P525L1666S12O0.box),(P525L1666S13O0.localLedger,P525L1666S13O0.packet,P525L1666S13O0.box),(P525L1666S14O0.localLedger,P525L1666S14O0.packet,P525L1666S14O0.box),(P525L1666S15O0.localLedger,P525L1666S15O0.packet,P525L1666S15O0.box),(P525L1785S0O0.localLedger,P525L1785S0O0.packet,P525L1785S0O0.box),(P525L1785S1O0.localLedger,P525L1785S1O0.packet,P525L1785S1O0.box),(P525L1785S2O0.localLedger,P525L1785S2O0.packet,P525L1785S2O0.box),(P525L1785S3O0.localLedger,P525L1785S3O0.packet,P525L1785S3O0.box),(P525L1785S4O0.localLedger,P525L1785S4O0.packet,P525L1785S4O0.box),(P525L1785S5O0.localLedger,P525L1785S5O0.packet,P525L1785S5O0.box),(P525L1785S6O0.localLedger,P525L1785S6O0.packet,P525L1785S6O0.box),(P525L1785S7O0.localLedger,P525L1785S7O0.packet,P525L1785S7O0.box),(P525L1785S8O0.localLedger,P525L1785S8O0.packet,P525L1785S8O0.box),(P525L1797S0O0.localLedger,P525L1797S0O0.packet,P525L1797S0O0.box),(P525L1797S1O0.localLedger,P525L1797S1O0.packet,P525L1797S1O0.box)]
private theorem batchOK_Part0525Block0005 : CropRoute.batchPackets batchRows_Part0525Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P525L1666S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1666S9O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1666S12O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1666S13O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1666S14O0
namespace FifthStrict.CloudRoute.Crop.P525L1666S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1666S15O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S6O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S7O0
namespace FifthStrict.CloudRoute.Crop.P525L1785S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1785S8O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1797S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1797S1O0
