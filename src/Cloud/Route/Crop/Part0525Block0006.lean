import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P525L1797S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,11870228714221056,5,9,1,4,5,12,0,57594661925589248,5,9,7,1,5,12,0,2592703398117632,5,9,7,1,4,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1797S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,49635500802429184,5,9,1,4,5,12,0,22422093235498752,5,9,7,1,4,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1797S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,4,5,12,0] [9,0,1,0,0],.corner [1,72057594037927936,6,9,7,1,4,5,12,1,1,0] [0],.land 525 1797 4 0,.corner [1,72057594037927936,6,9,1,8,4,5,12,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,9,7,1,8,4,5,12,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,9,1,8,4,5,12,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,3,-7,12005204453852930,-7,8838593852179465,-6,-16199205025559767,4,5,-2,328952055469322472,-4,-16502532188238364]⟩
def localLedger : Ledger := fun key => if key = (525,1797,4,0) then some [(0,2358079250676146),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-16502532188238364),(7534522176590839,8610882487532388),(-16199205025559767,-10878787173485114),(8838593852179465,12005204453852930),(-10878787173485114,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1797S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,0,2,1,4,1,1,1,1,0,0] [6,0,1,5,0,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1883S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,7,1,4,12,0] [0],.corner [1,72057594037927936,5,9,7,1,4,0,0] [0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,9,7,1,4,12,0] [6,0,9,0,2,10,0,0,0],.corner [1,72057594037927936,6,9,7,1,8,4,12,1,1,0] [0]],[0,1,-8,-8159090380113836,0,-5,7534522176590839,2,-1,17685594380071100,3,2,-1,17685594380071100,-6,-13598483966856393,0,1,-8,-8159090380113836,0,-5,7534522176590839,2,-1,17685594380071100,4,-6,-13598483966856393,-2,328952055469322472]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1883S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,7,1,4,12,0] [0],.land 525 1883 2 0,.corner [1,72057594037927936,5,9,7,1,4,12,0] [6,0,0]],[0,1,-7,5698762734754257,2,-5,8408612497612283]⟩
def localLedger : Ledger := fun key => if key = (525,1883,2,0) then some [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8408612497612283),(-16318180760227671,-10878787173485114),(5698762734754257,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1883S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,12,1,1,0] [6,0,9,0,2,1,0,0,0],.corner [1,72057594037927936,6,9,7,1,4,5,12,2,1,4,1,1,1,1,0,0] [6,0,9,0,2,5,0,1,0,0,0],.corner [1,72057594037927936,4,0,2,1,4,0] [0],.corner [1,72057594037927936,6,9,7,1,4,5,12,2,1,4,1,1,1,1,0,0] [0]],[0,1,2,-1,17685594380071100,3,-4,-13598483966856393,-2,328952055469322472]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1883S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,12,1,1,0] [0],.land 525 1883 4 0,.corner [1,72057594037927936,6,9,7,1,4,5,12,2,1,4,1,1,1,1,0,0] [0]],[0,1,-7,6671764353383742,2,-5,8352517101805637]⟩
def localLedger : Ledger := fun key => if key = (525,1883,4,0) then some [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(6458161865649291,8352517101805637),(-16318180760227671,-10878787173485114),(6671764353383742,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1883S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,9,7,1,11,4,2,0,3,1,1,2,1,0,0] [0],.land 525 1883 5 0],[0,1,-7,5087220022217528]⟩
def localLedger : Ledger := fun key => if key = (525,1883,5,0) then some [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5087220022217528,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1883S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,4,5,6,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,2,6,1,1,1,1,0,0] [0],.land 525 1884 0 0,.corner [1,72057594037927936,6,9,10,1,5,6,0,2,1,4,1,1,1,1,0,0] [0],.corner [3,61797826349064704,5,9,10,1,4,0,0,160880247008512,4,9,1,4,0,0,10098887441854720,5,9,1,4,5,12,0] [0]],[0,1,2,3,-7,11566855050890122,-7,10101829048074916,-6,-18658555930232161,4,-4,-16698017955679799]⟩
def localLedger : Ledger := fun key => if key = (525,1884,0,0) then some [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-19037877553598949,-16698017955679799),(6458161865649291,6996342021120065),(-18658555930232161,-16318180760227671),(10101829048074916,11566855050890122),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1884S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,1,4,5,6,0,2,1,5,1,1,1,1,0,0] [0],.land 525 1884 1 0,.corner [1,72057594037927936,5,9,10,1,5,6,0] [0]],[0,1,2,-7,11607535886180175,-7,8628925709079485]⟩
def localLedger : Ledger := fun key => if key = (525,1884,1,0) then some [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8628925709079485,11607535886180175),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1884S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.corner [1,72057594037927936,6,9,7,1,4,5,12,2,2,5,1,1,4,1,0,0] [0],.land 525 1884 2 0,.corner [1,72057594037927936,6,9,10,1,8,4,5,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,3,-7,11795713572434283,-7,8762834659535809,-6,-20909617153578520,0,-4,-17008989708509881]⟩
def localLedger : Ledger := fun key => if key = (525,1884,2,0) then some [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-17008989708509881),(6458161865649291,7534522176590839),(-20909617153578520,-16318180760227671),(8762834659535809,11795713572434283),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1884S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,10,1,4,5,6,2,2,5,1,1,4,1,0,0] [0],.land 525 1884 3 0,.corner [1,72057594037927936,6,9,10,1,8,5,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,0,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,-7,12393125070204234,-6,-20982367221095152,3,-4,-17111942716567511]⟩
def localLedger : Ledger := fun key => if key = (525,1884,3,0) then some [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-17111942716567511),(6458161865649291,7534522176590839),(-20982367221095152,-16318180760227671),(8610882487532388,12393125070204234),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1884S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 525 1884 4 0,.corner [1,72057594037927936,6,9,10,1,8,5,12,1,3,0] [0]],[0,1,-7,12839662377577572]⟩
def localLedger : Ledger := fun key => if key = (525,1884,4,0) then some [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,12839662377577572),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1884S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 525 1884 5 0,.corner [1,72057594037927936,8,9,10,1,8,5,4,0,12,2,2,6,1,1,8,1,0,0] [0]],[0,1,-7,12837100009533583]⟩
def localLedger : Ledger := fun key => if key = (525,1884,5,0) then some [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12837100009533583),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)] else (none)
end FifthStrict.CloudRoute.Crop.P525L1884S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(14148475504056880,17685594380071100),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [3,59646995116569600,5,9,10,1,4,0,0,1454402586988544,4,9,1,4,0,0,10956196334369792,5,9,1,4,5,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L1884S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0525Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P525L1797S2O0.localLedger,P525L1797S2O0.packet,P525L1797S2O0.box),(P525L1797S3O0.localLedger,P525L1797S3O0.packet,P525L1797S3O0.box),(P525L1797S4O0.localLedger,P525L1797S4O0.packet,P525L1797S4O0.box),(P525L1883S0O0.localLedger,P525L1883S0O0.packet,P525L1883S0O0.box),(P525L1883S1O0.localLedger,P525L1883S1O0.packet,P525L1883S1O0.box),(P525L1883S2O0.localLedger,P525L1883S2O0.packet,P525L1883S2O0.box),(P525L1883S3O0.localLedger,P525L1883S3O0.packet,P525L1883S3O0.box),(P525L1883S4O0.localLedger,P525L1883S4O0.packet,P525L1883S4O0.box),(P525L1883S5O0.localLedger,P525L1883S5O0.packet,P525L1883S5O0.box),(P525L1884S0O0.localLedger,P525L1884S0O0.packet,P525L1884S0O0.box),(P525L1884S1O0.localLedger,P525L1884S1O0.packet,P525L1884S1O0.box),(P525L1884S2O0.localLedger,P525L1884S2O0.packet,P525L1884S2O0.box),(P525L1884S3O0.localLedger,P525L1884S3O0.packet,P525L1884S3O0.box),(P525L1884S4O0.localLedger,P525L1884S4O0.packet,P525L1884S4O0.box),(P525L1884S5O0.localLedger,P525L1884S5O0.packet,P525L1884S5O0.box),(P525L1884S6O0.localLedger,P525L1884S6O0.packet,P525L1884S6O0.box)]
private theorem batchOK_Part0525Block0006 : CropRoute.batchPackets batchRows_Part0525Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P525L1797S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1797S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1797S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1797S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1797S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1883S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1883S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1883S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1883S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1883S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1883S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1883S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S0O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S1O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S2O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S3O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S4O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S5O0
namespace FifthStrict.CloudRoute.Crop.P525L1884S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0006 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0006 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L1884S6O0
