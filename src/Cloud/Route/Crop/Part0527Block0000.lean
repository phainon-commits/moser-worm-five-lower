import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L258S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(316572139403272702,318340698841279812),(0,7074237752028440),(-22437498545313047,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52744852313459456,4,2,7,1,5,0,19312741724468480,4,0,2,1,4,0] [0],.corner [2,16081653921328384,5,9,2,10,1,5,0,55975940116599552,4,2,7,1,5,0] [0],.corner [1,72057594037927936,4,2,7,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [1,72057594037927936,7,9,2,7,10,1,4,5,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,8,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [6,0,0],.corner [1,72057594037927936,6,9,2,7,10,1,4,0] [0],.corner [1,72057594037927936,7,9,2,7,10,1,11,5,2,1,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,4,9,2,1,4,0] [0]],[0,0,1,0,0,0,0,2,3,4,5,-7,11839963420357033,6,-1,15917034942063990,-1,15327515129394953,3,4,5,-7,11839963420357033,7,5,-7,11839963420357033,-1,15917034942063990,-1,15327515129394953,-8,-6799241983428197,-5,8341792409797000,-4,-21927555396555932,-2,317898558981778034,-5,8072702332061613,-2,317456419122276257,-3,1768559438007110,-4,-22097536446141637,-5,7534522176590839,3,-1,16506554754733027,0,8,-5,7534522176590839,9,-1,16506554754733027,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L258S0O0
namespace FifthStrict.CloudRoute.Crop.P527L258S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 258 2 0,.corner [1,72057594037927936,7,2,1,11,5,4,12,9,2,1,5,1,1,11,1,0,0] [0]],[0,1,-9,3111152915574054]⟩
def localLedger : Ledger := fun key => if key = (527,258,2,0) then some [(14148475504056880,18864634005409174),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,3111152915574054)] else (none)
end FifthStrict.CloudRoute.Crop.P527L258S2O0
namespace FifthStrict.CloudRoute.Crop.P527L326S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(15327515129394953,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-22097536446141637,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,8,5,6,2,1,4,1,1,1,1,0,0] [0],.land 527 326 0 0,.corner [1,72057594037927936,4,9,2,1,5,0] [6,0,0],.corner [3,38705343898408448,5,2,7,1,8,5,0,16885891381455360,4,2,7,1,5,0,16466358758064128,5,2,7,1,4,6,0] [0]],[0,1,2,-7,13074906643105374,3,-6,-16506960847967935,-6,-21328455521803678,3,-5,9873944745202149]⟩
def localLedger : Ledger := fun key => if key = (527,326,0,0) then some [(15327515129394953,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-22097536446141637,-21757574346970227),(8610882487532388,9873944745202149),(-21328455521803678,-16506960847967935),(12916323731298582,13074906643105374),(-10878787173485114,-8159090380113836),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S0O0
namespace FifthStrict.CloudRoute.Crop.P527L326S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 326 1 0,.corner [1,72057594037927936,5,9,2,1,11,5,0] [10,6,12,0,0,0,0]],[0,1,-7,14059292641016911]⟩
def localLedger : Ledger := fun key => if key = (527,326,1,0) then some [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14059292641016911),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S1O0
namespace FifthStrict.CloudRoute.Crop.P527L326S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,2,7,1,4,0] [0],.land 527 326 2 0,.corner [3,38705343898408448,5,2,7,1,8,5,0,16885891381455360,4,2,7,1,5,0,16466358758064128,5,2,7,1,4,6,0] [0]],[0,1,-7,10208985175592779,2,-5,10759023849314376]⟩
def localLedger : Ledger := fun key => if key = (527,326,2,0) then some [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10759023849314376),(-21757574346970227,-16318180760227671),(10208985175592779,12916323731298582),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S2O0
namespace FifthStrict.CloudRoute.Crop.P527L326S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,7,1,11,4,0] [0],.land 527 326 3 0,.corner [1,72057594037927936,7,2,7,1,11,4,5,6,2,0,3,1,1,7,1,0,0] [0],.corner [3,38705343898408448,5,2,7,1,8,5,0,16885891381455360,4,2,7,1,5,0,16466358758064128,5,2,7,1,4,6,0] [0]],[0,1,2,-9,7723353425222873,-7,10208985175592779,3,-5,10759023849314376]⟩
def localLedger : Ledger := fun key => if key = (527,326,3,0) then some [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10759023849314376),(-21757574346970227,-16318180760227671),(10208985175592779,12916323731298582),(-5439393586742557,0),(4305441243766194,7723353425222873)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S3O0
namespace FifthStrict.CloudRoute.Crop.P527L326S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 326 4 0,.corner [1,72057594037927936,5,2,1,8,5,6,0] [0]],[0,1,-7,14801557917201607]⟩
def localLedger : Ledger := fun key => if key = (527,326,4,0) then some [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14801557917201607),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S4O0
namespace FifthStrict.CloudRoute.Crop.P527L326S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 326 5 0,.corner [1,72057594037927936,3,2,1,5,0] [0]],[0,1,-7,14801557917201607]⟩
def localLedger : Ledger := fun key => if key = (527,326,5,0) then some [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14801557917201607),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S5O0
namespace FifthStrict.CloudRoute.Crop.P527L326S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 326 6 0,.corner [1,72057594037927936,3,2,1,5,0] [0]],[0,1,-7,14801557917201607]⟩
def localLedger : Ledger := fun key => if key = (527,326,6,0) then some [(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14801557917201607),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L326S6O0
namespace FifthStrict.CloudRoute.Crop.P527L328S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10225422953944710,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,4,0] [0],.land 527 328 0 0,.corner [1,72057594037927936,4,2,7,1,4,0] [0]],[0,0,1,-8,-10044240618919805,-7,11373643421116523,2,-5,10760303592184489]⟩
def localLedger : Ledger := fun key => if key = (527,328,0,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10225422953944710,10760303592184489),(-21757574346970227,-16318180760227671),(11373643421116523,12916323731298582),(-10044240618919805,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S0O0
namespace FifthStrict.CloudRoute.Crop.P527L328S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,4,0] [0],.land 527 328 1 0],[0,1,-7,10980162840809252]⟩
def localLedger : Ledger := fun key => if key = (527,328,1,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(10980162840809252,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S1O0
namespace FifthStrict.CloudRoute.Crop.P527L328S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,4,0] [0],.land 527 328 2 0],[0,1,-7,10599512115120435]⟩
def localLedger : Ledger := fun key => if key = (527,328,2,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(10599512115120435,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S2O0
namespace FifthStrict.CloudRoute.Crop.P527L328S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,7,1,4,0] [0],.land 527 328 3 0],[0,1,-7,10220895575311308]⟩
def localLedger : Ledger := fun key => if key = (527,328,3,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10220895575311308,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S3O0
namespace FifthStrict.CloudRoute.Crop.P527L328S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,10,1,4,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,2,7,10,1,4,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.land 527 328 4 0],[0,1,2,3,-9,962878247243096,-8,-9605129567188017,-7,11053069273304947]⟩
def localLedger : Ledger := fun key => if key = (527,328,4,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(11053069273304947,12916323731298582),(-9605129567188017,-5439393586742557),(962878247243096,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S4O0
namespace FifthStrict.CloudRoute.Crop.P527L328S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,10,1,4,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,2,7,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.land 527 328 5 0],[0,1,2,3,-9,788962200000974,-8,-9821842060681145,-7,10646532577533944]⟩
def localLedger : Ledger := fun key => if key = (527,328,5,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(10646532577533944,12916323731298582),(-9821842060681145,-5439393586742557),(788962200000974,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S5O0
namespace FifthStrict.CloudRoute.Crop.P527L328S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,7,10,1,4,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,2,7,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.land 527 328 6 0,.corner [1,72057594037927936,4,9,2,1,5,0] [0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [0],.corner [1,72057594037927936,5,9,2,1,5,6,0] [0],.corner [1,72057594037927936,7,9,2,10,1,8,5,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,10,1,11,5,4,2,0,4,1,1,2,1,0,0] [0]],[0,1,2,3,-9,647199692370457,-8,-9865218570564156,4,5,5,6,7,8,-9,2152720621883097,-6,-19037877553598949,-8,-8159090380113836,-3,3537118876014220,-2,314803579965265592,-7,12572122618977911,-7,10258238702845523]⟩
def localLedger : Ledger := fun key => if key = (527,328,6,0) then some [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10258238702845523,12572122618977911),(-9865218570564156,-5439393586742557),(647199692370457,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L328S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P527L258S0O0.localLedger,P527L258S0O0.packet,P527L258S0O0.box),(P527L258S2O0.localLedger,P527L258S2O0.packet,P527L258S2O0.box),(P527L326S0O0.localLedger,P527L326S0O0.packet,P527L326S0O0.box),(P527L326S1O0.localLedger,P527L326S1O0.packet,P527L326S1O0.box),(P527L326S2O0.localLedger,P527L326S2O0.packet,P527L326S2O0.box),(P527L326S3O0.localLedger,P527L326S3O0.packet,P527L326S3O0.box),(P527L326S4O0.localLedger,P527L326S4O0.packet,P527L326S4O0.box),(P527L326S5O0.localLedger,P527L326S5O0.packet,P527L326S5O0.box),(P527L326S6O0.localLedger,P527L326S6O0.packet,P527L326S6O0.box),(P527L328S0O0.localLedger,P527L328S0O0.packet,P527L328S0O0.box),(P527L328S1O0.localLedger,P527L328S1O0.packet,P527L328S1O0.box),(P527L328S2O0.localLedger,P527L328S2O0.packet,P527L328S2O0.box),(P527L328S3O0.localLedger,P527L328S3O0.packet,P527L328S3O0.box),(P527L328S4O0.localLedger,P527L328S4O0.packet,P527L328S4O0.box),(P527L328S5O0.localLedger,P527L328S5O0.packet,P527L328S5O0.box),(P527L328S6O0.localLedger,P527L328S6O0.packet,P527L328S6O0.box)]
private theorem batchOK_Part0527Block0000 : CropRoute.batchPackets batchRows_Part0527Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L258S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L258S0O0
namespace FifthStrict.CloudRoute.Crop.P527L258S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L258S2O0
namespace FifthStrict.CloudRoute.Crop.P527L326S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S0O0
namespace FifthStrict.CloudRoute.Crop.P527L326S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S1O0
namespace FifthStrict.CloudRoute.Crop.P527L326S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S2O0
namespace FifthStrict.CloudRoute.Crop.P527L326S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S3O0
namespace FifthStrict.CloudRoute.Crop.P527L326S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S4O0
namespace FifthStrict.CloudRoute.Crop.P527L326S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S5O0
namespace FifthStrict.CloudRoute.Crop.P527L326S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L326S6O0
namespace FifthStrict.CloudRoute.Crop.P527L328S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S0O0
namespace FifthStrict.CloudRoute.Crop.P527L328S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S1O0
namespace FifthStrict.CloudRoute.Crop.P527L328S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S2O0
namespace FifthStrict.CloudRoute.Crop.P527L328S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S3O0
namespace FifthStrict.CloudRoute.Crop.P527L328S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S4O0
namespace FifthStrict.CloudRoute.Crop.P527L328S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S5O0
namespace FifthStrict.CloudRoute.Crop.P527L328S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L328S6O0
