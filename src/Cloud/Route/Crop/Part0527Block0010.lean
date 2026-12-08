import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L645S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,1,4,5,6,0] [0],.land 527 645 17 0,.corner [1,72057594037927936,3,0,1,4,0] [0],.corner [1,72057594037927936,5,0,10,1,4,5,0] [0],.corner [1,72057594037927936,4,0,7,1,5,0] [0],.corner [1,72057594037927936,4,0,1,4,5,0] [0],.corner [1,72057594037927936,8,0,9,10,1,11,4,5,6,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,10,1,11,5,0] [0],.corner [1,72057594037927936,7,0,9,1,11,4,5,6,2,0,3,1,1,9,1,0,0] [0]],[0,1,-6,-14520310642488111,2,-5,15134444546106444,3,3,4,3,5,-6,-13598483966856393,5,-7,16683584819594002,-2,308613621932240706,-3,3537118876014220,-1,4716158501352293,5,4,6,5,-6,-13598483966856393,7,-7,16683584819594002,-2,308613621932240706,8,-3,10611356628042660,-1,4716158501352293,-3,7074237752028440,-4,-12676570101535886]⟩
def localLedger : Ledger := fun key => if key = (527,645,17,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12676570101535886),(12916323731298582,15134444546106444),(-14520310642488111,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L645S17O0
namespace FifthStrict.CloudRoute.Crop.P527L645S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,1,4,5,6,0] [0],.land 527 645 18 0,.corner [1,72057594037927936,3,0,1,4,0] [0],.corner [1,72057594037927936,6,0,1,11,4,5,9,2,2,5,1,1,4,1,0,0] [10,2,5,0,4,0,12,1,0,0,0,0,0],.corner [1,72057594037927936,5,0,1,11,4,5,0] [0]],[0,1,-6,-14520310642488111,2,-5,15134444546106444,3,4,-3,7074237752028440,-4,-12676570101535886]⟩
def localLedger : Ledger := fun key => if key = (527,645,18,0) then some [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-12676570101535886),(12916323731298582,15134444546106444),(-14520310642488111,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P527L645S18O0
namespace FifthStrict.CloudRoute.Crop.P527L646S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,0,10,1,5,2,3,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,2,9,10,1,5,0] [0],.corner [1,72057594037927936,5,9,0,10,1,5,0] [0],.corner [1,72057594037927936,5,2,0,10,1,5,0] [0],.corner [1,72057594037927936,5,2,9,0,1,5,0] [0],.corner [1,72057594037927936,7,2,0,10,1,11,5,9,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,2,9,0,10,1,4,5,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,10,1,5,2,0] [0],.corner [1,72057594037927936,6,9,2,0,10,1,5,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,0,10,1,5,9,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,4,2,0,1,5,0] [0],.corner [1,72057594037927936,5,9,0,1,5,6,0] [0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [0],.corner [1,72057594037927936,5,9,10,1,5,6,0] [0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [10,0,2,0,12,0,0],.corner [1,72057594037927936,5,2,10,1,5,9,0] [0],.corner [1,72057594037927936,3,2,1,5,0] [0],.corner [1,72057594037927936,6,9,2,10,1,5,6,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,11,5,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,10,1,5,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [2,0,9,0,4,6,10,0,0,0,0],.corner [1,72057594037927936,6,9,2,0,10,1,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,2,1,5,6,9,0] [0],.corner [1,72057594037927936,5,2,10,1,5,6,0] [0],.corner [1,72057594037927936,6,2,10,1,11,5,9,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,5,6,0] [0]],[0,1,1,2,1,1,3,4,5,2,6,-9,3229080932824645,7,-5,11839963420357033,-4,-20397725950284588,-3,5305678314021330,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,8,1,1,9,10,11,12,-4,-20397725950284588,-3,5305678314021330,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,-1,2358079250676146,-6,-16658142859399081,-2,310382181370247816,-3,3537118876014220,13,1,1,14,1,1,15,13,3,-5,11839963420357033,13,3,-5,11839963420357033,-4,-20397725950284588,-3,5305678314021330,16,4,-5,11839963420357033,13,3,-5,11839963420357033,-4,-20397725950284588,17,11,-5,11839963420357033,18,19,-9,3229080932824645,12,-5,11839963420357033,-4,-20397725950284588,-3,5305678314021330,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,14,1,1,13,13,20,9,21,-1,8253277377366513,-9,3229080932824645,-5,11839963420357033,13,20,0,21,-1,8253277377366513,-9,3229080932824645,-5,11839963420357033,-4,-20397725950284588,-3,5305678314021330,16,16,10,16,-1,8253277377366513,-9,3229080932824645,-5,11839963420357033,13,13,22,13,-1,8253277377366513,-9,3229080932824645,-5,11839963420357033,-4,-20397725950284588,23,24,25,-9,3229080932824645,-5,11839963420357033,26,14,19,-9,3229080932824645,-5,11839963420357033,-4,-20397725950284588,-3,5305678314021330,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,-1,7074237752028440,-6,-16658142859399081,-2,310382181370247816,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L646S0O0
namespace FifthStrict.CloudRoute.Crop.P527L646S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16998104958570491,-16318180760227671),(16145404664123228,16683584819594002),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,5,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,6,2,9,10,1,5,6,2,2,5,1,1,1,1,0,0] [0],.corner [2,14289624705466624,5,9,2,10,1,5,0,57767969332461312,4,9,2,1,5,0] [0],.corner [1,72057594037927936,5,2,10,1,5,9,0] [0],.corner [1,72057594037927936,3,2,1,5,0] [0],.corner [1,72057594037927936,6,2,10,1,5,6,9,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,10,1,11,5,9,2,1,4,1,1,1,1,0,0] [0]],[0,1,1,2,1,1,3,4,5,6,6,7,-9,3229080932824645,-5,9687242798473936,-4,-20397725950284588,-3,5305678314021330,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,1,-7,16414494741858615,-9,2152720621883097,5,-1,2358079250676146,-6,-16658142859399081,-2,310382181370247816,-3,3537118876014220,0,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L646S1O0
namespace FifthStrict.CloudRoute.Crop.P527L646S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 646 2 0,.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,0,1,4,5,6,0] [0]],[0,1,-7,16616618094574855,2,-5,12618903129603274]⟩
def localLedger : Ledger := fun key => if key = (527,646,2,0) then some [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12618903129603274),(-19037877553598949,-16318180760227671),(16145404664123228,16616618094574855),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L646S2O0
namespace FifthStrict.CloudRoute.Crop.P527L646S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,6,9,2,0,1,5,12,2,3,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,5,9,2,1,5,12,0] [0],.corner [1,72057594037927936,6,9,2,0,1,5,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,9,2,0,1,11,5,12,2,3,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,9,2,1,11,5,12,1,1,0] [0],.corner [1,72057594037927936,7,9,2,0,1,11,5,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [2,0,9,0,4,6,10,0,0,0,0]],[0,1,0,0,0,2,3,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,0,4,0,0,0,5,6,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,-3,3537118876014220,7,0,0,0,0,5,4,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,2,-1,7074237752028440,-6,-17678029156913310,0,-7,16683584819594002,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L646S3O0
namespace FifthStrict.CloudRoute.Crop.P527L646S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,9,2,0,1,5,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [0],.corner [1,72057594037927936,5,0,1,11,5,9,0] [0],.corner [1,72057594037927936,5,9,2,1,11,5,0] [0],.corner [1,72057594037927936,6,9,2,0,1,11,5,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [0],.corner [3,10930377964050432,5,9,2,10,1,5,0,13253248325612800,4,0,1,5,6,0,47873967748264704,4,9,2,1,5,0] [0],.corner [1,72057594037927936,6,9,2,10,1,11,5,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,9,0,1,11,5,0] [0],.corner [1,72057594037927936,4,9,2,1,5,0] [2,0,0],.corner [1,72057594037927936,5,2,1,11,5,9,0] [0],.corner [1,72057594037927936,6,2,7,1,11,5,9,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,6,9,2,7,1,11,5,0] [0],.corner [1,72057594037927936,6,9,2,1,11,5,12,1,2,0] [0]],[0,1,0,0,0,2,1,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,0,3,0,0,0,4,5,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,-3,3537118876014220,0,0,0,0,4,1,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,0,0,0,4,0,0,6,7,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,0,-7,16414494741858615,8,-3,1768559438007110,4,-9,6458161865649291,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,7074237752028440,-6,-17678029156913310,0,-7,16683584819594002,0,0,0,0,4,9,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,0,0,0,4,0,0,10,11,12,-5,11839963420357033,4,13,-5,11839963420357033,-4,-20397725950284588,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,0,-7,16414494741858615,4,-3,5305678314021330,14,-9,6458161865649291,-5,10763603109415485,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,7074237752028440,-6,-17678029156913310,0,-7,16683584819594002,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L646S4O0
namespace FifthStrict.CloudRoute.Crop.P527L646S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,1,4,5,2,0] [0],.corner [1,72057594037927936,7,9,0,10,1,4,5,6,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,2,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,5,9,0,10,1,4,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,2,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,4,5,6,2,2,1,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,0,10,1,5,0] [0],.corner [1,72057594037927936,5,9,0,1,5,6,0] [0],.corner [1,72057594037927936,4,9,10,1,4,0] [0]],[0,1,2,2,2,2,3,4,0,-3,5305678314021330,-9,2152720621883097,5,-5,15069044353181679,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,2,2,2,6,7,2,2,7,8,-8,-6799241983428197,-6,-16488161809813376,-2,310824321229749594,2,-7,16414494741858615,-3,5305678314021330,-9,2152720621883097,9,-5,15069044353181679,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,7074237752028440,-6,-17678029156913310,2,-7,16683584819594002,-3,3537118876014220,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L646S5O0
namespace FifthStrict.CloudRoute.Crop.P527L646S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-19037877553598949,-16318180760227671),(16145404664123228,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,5,6,0] [0],.corner [1,72057594037927936,5,2,9,1,4,5,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,2,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,4,9,1,11,5,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,2,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,2,9,1,11,4,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,4,5,6,2,2,1,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,9,1,4,2,0] [0],.corner [1,72057594037927936,7,9,1,11,4,5,6,2,2,1,5,1,1,11,1,0,0] [0]],[0,1,0,0,0,2,3,-9,2152720621883097,4,-5,15069044353181679,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,2358079250676146,-6,-17678029156913310,0,-7,16683584819594002,5,-3,10611356628042660,0,0,0,0,2,3,-9,2152720621883097,4,-5,15069044353181679,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,0,0,0,6,3,-9,2152720621883097,7,-5,15069044353181679,-6,-16658142859399081,-2,310382181370247816,-6,-16998104958570491,-1,7074237752028440,-6,-17678029156913310,0,-7,16683584819594002,8,-3,10611356628042660,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L646S6O0
namespace FifthStrict.CloudRoute.Crop.P527L656S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,7516377611530217),(-16318180760227671,-14958332363542032),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(16145404664123228,16414494741858615),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,0,10,1,4,5,12,1,4,0] [0],.corner [2,68102439339298304,5,9,1,11,5,12,0,3955154698629632,4,9,1,5,12,0] [0],.corner [3,16077147758027520,5,9,1,11,5,12,0,43749736028077056,5,9,0,1,4,5,0,12230710251823360,5,9,0,10,1,5,0] [0],.corner [3,16077147758027776,5,9,1,11,5,12,0,43749736028076800,5,9,0,1,4,5,0,12230710251823360,5,9,0,10,1,5,0] [0]],[0,1,2,-8,-6119317785085377,1,3,-8,-6119317785085377,-1,3537118876014219,-1,2358079250676146]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L656S0O0
namespace FifthStrict.CloudRoute.Crop.P527L656S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,7516377611530217),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(16145404664123228,16414494741858615),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.land 527 656 1 0],[0,1,-9,2375768419044039]⟩
def localLedger : Ledger := fun key => if key = (527,656,1,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,7516377611530217),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(16145404664123228,16414494741858615),(-6799241983428197,-5439393586742557),(2375768419044039,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S1O0
namespace FifthStrict.CloudRoute.Crop.P527L656S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,1909268940420608,5,9,10,1,4,5,0,70148325097507328,5,9,1,11,5,12,0] [0],.corner [2,68102439339298304,5,9,1,11,5,12,0,3955154698629632,4,9,1,5,12,0] [0],.corner [1,72057594037927936,5,9,10,1,4,5,0] [0],.land 527 656 2 0,.corner [1,72057594037927936,8,9,0,7,1,11,4,5,12,2,0,4,1,1,0,1,0,0] [0],.corner [2,70139953534280960,5,9,1,11,5,12,0,1917640503646976,5,9,10,1,4,5,0] [0]],[0,1,2,3,4,-9,3949765680170923,-9,2753662941760906,-8,-6227298701838996,1,-7,16531984288649487,-6,-14650048899401519,5,-5,11354798198547785,5,-4,-13958263570720093]⟩
def localLedger : Ledger := fun key => if key = (527,656,2,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13958263570720093),(10763603109415485,11354798198547785),(-14650048899401519,-13598483966856393),(16145404664123228,16531984288649487),(-6227298701838996,-5439393586742557),(2753662941760906,3949765680170923)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S2O0
namespace FifthStrict.CloudRoute.Crop.P527L656S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,8,5,12,2,0,3,1,1,2,1,0,0] [0],.land 527 656 3 0],[0,1,-5,8925238785554431]⟩
def localLedger : Ledger := fun key => if key = (527,656,3,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(8925238785554431,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S3O0
namespace FifthStrict.CloudRoute.Crop.P527L656S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,8,5,12,2,0,4,1,1,2,1,0,0] [0],.land 527 656 4 0],[0,1,-5,8821500349721788]⟩
def localLedger : Ledger := fun key => if key = (527,656,4,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(8821500349721788,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S4O0
namespace FifthStrict.CloudRoute.Crop.P527L656S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 656 6 0,.corner [2,67943213242681600,5,9,1,11,5,12,0,4114380795246336,5,9,1,4,5,12,0] [0]],[0,1,-5,12205338656685752]⟩
def localLedger : Ledger := fun key => if key = (527,656,6,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(10763603109415485,12205338656685752),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S6O0
namespace FifthStrict.CloudRoute.Crop.P527L656S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,8,5,12,2,0,4,1,1,2,1,0,0] [0],.land 527 656 9 0],[0,1,-5,8717761913889144]⟩
def localLedger : Ledger := fun key => if key = (527,656,9,0) then some [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-12238635570170754),(8717761913889144,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16683584819594002),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L656S9O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0010 : List (Ledger × CropRoute.Packet × Box) := [(P527L645S17O0.localLedger,P527L645S17O0.packet,P527L645S17O0.box),(P527L645S18O0.localLedger,P527L645S18O0.packet,P527L645S18O0.box),(P527L646S0O0.localLedger,P527L646S0O0.packet,P527L646S0O0.box),(P527L646S1O0.localLedger,P527L646S1O0.packet,P527L646S1O0.box),(P527L646S2O0.localLedger,P527L646S2O0.packet,P527L646S2O0.box),(P527L646S3O0.localLedger,P527L646S3O0.packet,P527L646S3O0.box),(P527L646S4O0.localLedger,P527L646S4O0.packet,P527L646S4O0.box),(P527L646S5O0.localLedger,P527L646S5O0.packet,P527L646S5O0.box),(P527L646S6O0.localLedger,P527L646S6O0.packet,P527L646S6O0.box),(P527L656S0O0.localLedger,P527L656S0O0.packet,P527L656S0O0.box),(P527L656S1O0.localLedger,P527L656S1O0.packet,P527L656S1O0.box),(P527L656S2O0.localLedger,P527L656S2O0.packet,P527L656S2O0.box),(P527L656S3O0.localLedger,P527L656S3O0.packet,P527L656S3O0.box),(P527L656S4O0.localLedger,P527L656S4O0.packet,P527L656S4O0.box),(P527L656S6O0.localLedger,P527L656S6O0.packet,P527L656S6O0.box),(P527L656S9O0.localLedger,P527L656S9O0.packet,P527L656S9O0.box)]
private theorem batchOK_Part0527Block0010 : CropRoute.batchPackets batchRows_Part0527Block0010 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L645S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L645S17O0
namespace FifthStrict.CloudRoute.Crop.P527L645S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L645S18O0
namespace FifthStrict.CloudRoute.Crop.P527L646S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S0O0
namespace FifthStrict.CloudRoute.Crop.P527L646S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S1O0
namespace FifthStrict.CloudRoute.Crop.P527L646S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S2O0
namespace FifthStrict.CloudRoute.Crop.P527L646S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S3O0
namespace FifthStrict.CloudRoute.Crop.P527L646S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S4O0
namespace FifthStrict.CloudRoute.Crop.P527L646S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S5O0
namespace FifthStrict.CloudRoute.Crop.P527L646S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L646S6O0
namespace FifthStrict.CloudRoute.Crop.P527L656S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S0O0
namespace FifthStrict.CloudRoute.Crop.P527L656S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S1O0
namespace FifthStrict.CloudRoute.Crop.P527L656S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S2O0
namespace FifthStrict.CloudRoute.Crop.P527L656S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S3O0
namespace FifthStrict.CloudRoute.Crop.P527L656S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S4O0
namespace FifthStrict.CloudRoute.Crop.P527L656S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S6O0
namespace FifthStrict.CloudRoute.Crop.P527L656S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0010 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0010 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L656S9O0
