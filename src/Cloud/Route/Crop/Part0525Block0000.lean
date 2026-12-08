import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P525L118S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 118 1 0,.corner [1,72057594037927936,5,2,10,1,5,9,0] [0]],[0,1,-7,8229543611820509]⟩
def localLedger : Ledger := fun key => if key = (525,118,1,0) then some [(16506554754733027,17096074567402063),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,3229080932824645),(-19037877553598949,-16318180760227671),(6458161865649291,8229543611820509),(-8159090380113836,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L118S1O0
namespace FifthStrict.CloudRoute.Crop.P525L118S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 118 2 0,.corner [1,72057594037927936,6,9,2,10,1,8,5,1,4,0] [0]],[0,1,-7,8159080652338640]⟩
def localLedger : Ledger := fun key => if key = (525,118,2,0) then some [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8159080652338640),(-8159090380113836,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L118S2O0
namespace FifthStrict.CloudRoute.Crop.P525L118S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,0,3,1,1,2,1,0,0] [0],.land 525 118 3 0],[0,1,-7,4643186716237008]⟩
def localLedger : Ledger := fun key => if key = (525,118,3,0) then some [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4643186716237008,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L118S3O0
namespace FifthStrict.CloudRoute.Crop.P525L118S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 118 4 0,.corner [1,72057594037927936,6,9,2,10,1,8,5,1,4,0] [0]],[0,1,-7,7483703558395592]⟩
def localLedger : Ledger := fun key => if key = (525,118,4,0) then some [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7483703558395592),(-8159090380113836,-5439393586742557),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L118S4O0
namespace FifthStrict.CloudRoute.Crop.P525L410S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,7,10,1,4,0] [0],.land 525 410 0 0],[0,1,-7,10220895575311308]⟩
def localLedger : Ledger := fun key => if key = (525,410,0,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10220895575311308,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S0O0
namespace FifthStrict.CloudRoute.Crop.P525L410S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,10,1,4,2,2,5,1,1,10,1,0,0] [0],.land 525 410 1 0],[0,1,-7,8998460109736072]⟩
def localLedger : Ledger := fun key => if key = (525,410,1,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8998460109736072,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S1O0
namespace FifthStrict.CloudRoute.Crop.P525L410S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,10,1,4,2,2,5,1,1,10,1,0,0] [0],.land 525 410 2 0],[0,1,-7,9247563932901129]⟩
def localLedger : Ledger := fun key => if key = (525,410,2,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9247563932901129,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S2O0
namespace FifthStrict.CloudRoute.Crop.P525L410S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,7,10,1,4,0] [0],.land 525 410 3 0,.corner [1,72057594037927936,6,2,9,7,10,1,4,2,2,5,1,1,10,1,0,0] [0]],[0,1,-7,9610521636949874,2,-5,10748464529484058]⟩
def localLedger : Ledger := fun key => if key = (525,410,3,0) then some [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10748464529484058),(-21757574346970227,-16318180760227671),(9610521636949874,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S3O0
namespace FifthStrict.CloudRoute.Crop.P525L410S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,7,10,1,4,0] [0],.land 525 410 4 0],[0,1,-7,9001736568536976]⟩
def localLedger : Ledger := fun key => if key = (525,410,4,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9001736568536976,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S4O0
namespace FifthStrict.CloudRoute.Crop.P525L410S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 410 5 0,.corner [1,72057594037927936,6,2,10,1,8,5,6,2,0,3,1,1,10,1,0,0] [0]],[0,1,-7,14058394803395199]⟩
def localLedger : Ledger := fun key => if key = (525,410,5,0) then some [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14058394803395199),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S5O0
namespace FifthStrict.CloudRoute.Crop.P525L410S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 410 6 0,.corner [1,72057594037927936,6,2,10,1,8,5,6,1,3,0] [0]],[0,1,-7,14914480813970325]⟩
def localLedger : Ledger := fun key => if key = (525,410,6,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14914480813970325),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S6O0
namespace FifthStrict.CloudRoute.Crop.P525L410S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,7,10,1,4,0] [0],.land 525 410 7 0],[0,1,-7,9251909726397556]⟩
def localLedger : Ledger := fun key => if key = (525,410,7,0) then some [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(9251909726397556,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S7O0
namespace FifthStrict.CloudRoute.Crop.P525L410S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 410 9 0,.corner [1,72057594037927936,6,9,2,10,1,8,4,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,12904638151273452]⟩
def localLedger : Ledger := fun key => if key = (525,410,9,0) then some [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12904638151273452),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S9O0
namespace FifthStrict.CloudRoute.Crop.P525L410S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 410 12 0,.corner [1,72057594037927936,5,2,10,1,8,4,0] [0]],[0,1,-7,12606557502016756]⟩
def localLedger : Ledger := fun key => if key = (525,410,12,0) then some [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12606557502016756),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S12O0
namespace FifthStrict.CloudRoute.Crop.P525L410S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,1,8,4,0] [0],.corner [1,72057594037927936,6,2,7,10,1,8,4,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,9,10,1,8,4,2,2,5,1,1,1,1,0,0] [0],.land 525 410 13 0,.corner [1,72057594037927936,5,2,10,1,8,4,0] [0]],[0,1,2,3,-9,-1823888673794775,4,-7,11174092884795410,-7,9120612863725107,4,-6,-12077447235907534,-5,8630889999092959]⟩
def localLedger : Ledger := fun key => if key = (525,410,13,0) then some [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8630889999092959,10763603109415485),(-16318180760227671,-12077447235907534),(9120612863725107,11174092884795410),(-5439393586742557,0),(-1823888673794775,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L410S13O0
namespace FifthStrict.CloudRoute.Crop.P525L457S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(308613621932240706,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8072702332061613,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,5,6,2,3,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,5,6,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,6,9,2,10,1,5,2,0,3,1,1,9,1,0,0] [10,0,2,0,12,0,5,0,4,6,0,0,0],.corner [1,72057594037927936,8,0,9,2,10,1,11,5,6,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,1,5,6,1,2,0] [0],.corner [1,72057594037927936,7,0,2,10,1,11,5,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,4,5,6,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,1,3,-9,-2152720621883098,-6,-19037877553598949,-3,10611356628042660,4,5,-3,10611356628042660,-8,-2719696793371279,6,-4,-13598483966856393,1,-1,14148475504056880,-3,7074237752028440]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P525L457S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0525Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P525L118S1O0.localLedger,P525L118S1O0.packet,P525L118S1O0.box),(P525L118S2O0.localLedger,P525L118S2O0.packet,P525L118S2O0.box),(P525L118S3O0.localLedger,P525L118S3O0.packet,P525L118S3O0.box),(P525L118S4O0.localLedger,P525L118S4O0.packet,P525L118S4O0.box),(P525L410S0O0.localLedger,P525L410S0O0.packet,P525L410S0O0.box),(P525L410S1O0.localLedger,P525L410S1O0.packet,P525L410S1O0.box),(P525L410S2O0.localLedger,P525L410S2O0.packet,P525L410S2O0.box),(P525L410S3O0.localLedger,P525L410S3O0.packet,P525L410S3O0.box),(P525L410S4O0.localLedger,P525L410S4O0.packet,P525L410S4O0.box),(P525L410S5O0.localLedger,P525L410S5O0.packet,P525L410S5O0.box),(P525L410S6O0.localLedger,P525L410S6O0.packet,P525L410S6O0.box),(P525L410S7O0.localLedger,P525L410S7O0.packet,P525L410S7O0.box),(P525L410S9O0.localLedger,P525L410S9O0.packet,P525L410S9O0.box),(P525L410S12O0.localLedger,P525L410S12O0.packet,P525L410S12O0.box),(P525L410S13O0.localLedger,P525L410S13O0.packet,P525L410S13O0.box),(P525L457S0O0.localLedger,P525L457S0O0.packet,P525L457S0O0.box)]
private theorem batchOK_Part0525Block0000 : CropRoute.batchPackets batchRows_Part0525Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P525L118S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L118S1O0
namespace FifthStrict.CloudRoute.Crop.P525L118S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L118S2O0
namespace FifthStrict.CloudRoute.Crop.P525L118S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L118S3O0
namespace FifthStrict.CloudRoute.Crop.P525L118S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L118S4O0
namespace FifthStrict.CloudRoute.Crop.P525L410S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S0O0
namespace FifthStrict.CloudRoute.Crop.P525L410S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S1O0
namespace FifthStrict.CloudRoute.Crop.P525L410S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S2O0
namespace FifthStrict.CloudRoute.Crop.P525L410S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S3O0
namespace FifthStrict.CloudRoute.Crop.P525L410S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S4O0
namespace FifthStrict.CloudRoute.Crop.P525L410S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S5O0
namespace FifthStrict.CloudRoute.Crop.P525L410S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S6O0
namespace FifthStrict.CloudRoute.Crop.P525L410S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S7O0
namespace FifthStrict.CloudRoute.Crop.P525L410S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S9O0
namespace FifthStrict.CloudRoute.Crop.P525L410S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S12O0
namespace FifthStrict.CloudRoute.Crop.P525L410S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L410S13O0
namespace FifthStrict.CloudRoute.Crop.P525L457S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L457S0O0
