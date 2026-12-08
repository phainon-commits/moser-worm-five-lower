import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2493S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,5,6,1,2,0] [0],.corner [1,72057594037927936,7,0,2,7,1,8,4,5,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,1,8,4,5,2,0,4,1,1,2,1,0,0] [1,8,2,5,4,0,0,0,0,0,0],.corner [1,72057594037927936,7,0,2,7,1,8,4,5,2,0,4,1,1,2,1,0,0] [8,0,0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-5,9687242798473936,1,-4,-18187972305670425,1,-4,-18017991256084720,2,-1,3537118876014219,1,-2,313477160386760259,1,-2,313919300246262037,3,-6,-14958332363542032,4,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2493S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,5,9,1,2,0] [0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-3,8842797190035550]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2493S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12918559768513574),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,8,4,5,0] [0],.land 527 2499 0 0],[0,1,-9,3348035770790278]⟩
def localLedger : Ledger := fun key => if key = (527,2499,0,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12918559768513574),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(3348035770790278,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2499S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2499 3 0,.corner [1,72057594037927936,5,0,7,1,8,5,0] [0]],[0,1,-7,16503368776905145]⟩
def localLedger : Ledger := fun key => if key = (527,2499,3,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,16503368776905145),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2499S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,1,11,5,0] [0],.corner [1,72057594037927936,5,0,7,1,8,5,0] [0],.corner [2,43875213562797824,4,0,1,11,5,0,28182380475130112,5,0,7,1,8,5,0] [0],.corner [2,44735621122767616,4,0,1,11,5,0,27321972915160320,5,0,7,1,8,5,0] [0]],[0,1,-7,16145404664123228,2,-8,-1359848396685640,3,-3,5305678314021330]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2499S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2499 7 0,.corner [1,72057594037927936,7,0,7,1,11,5,12,9,1,1,0] [0],.corner [1,72057594037927936,5,0,7,1,11,5,0] [0],.corner [1,72057594037927936,5,0,7,1,8,5,0] [0]],[0,1,-9,5832784815633221,2,-8,-2740388491787239,3,-7,15750873484094885]⟩
def localLedger : Ledger := fun key => if key = (527,2499,7,0) then some [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,15750873484094885),(-5439393586742557,-2740388491787239),(4305441243766194,5832784815633221)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2499S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-18697915454427540,-18357953355256130),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,7,1,8,4,5,0,2,2,1,5,1,1,8,1,0,0] [8,0,0],.land 527 2503 0 0],[0,0,1,-9,2583542167996762,-7,11826134126909274]⟩
def localLedger : Ledger := fun key => if key = (527,2503,0,0) then some [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-18697915454427540,-18357953355256130),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(11826134126909274,12916323731298582),(-4079545190056918,-2719696793371279),(2583542167996762,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2503S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18697915454427540),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,4,5,9,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,7,10,1,4,5,2,0,3,1,1,2,1,0,0] [0],.land 527 2503 1 0],[0,1,2,-9,2340409037073687,-7,11675980512453040]⟩
def localLedger : Ledger := fun key => if key = (527,2503,1,0) then some [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18697915454427540),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(11675980512453040,12916323731298582),(-4079545190056918,-2719696793371279),(2340409037073687,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2503S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,7,1,11,4,5,12,2,2,6,1,1,1,1,0,0] [0],.land 527 2503 2 0],[0,1,-7,10985896463566850]⟩
def localLedger : Ledger := fun key => if key = (527,2503,2,0) then some [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10985896463566850,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2503S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,1,4,1,1,10,1,0,0] [0],.land 527 2503 3 0],[0,1,-7,11051677841164075]⟩
def localLedger : Ledger := fun key => if key = (527,2503,3,0) then some [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11051677841164075,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2503S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,2,7,1,11,4,5,12,0,2,2,6,1,1,1,1,0,2,1,5,1,1,0,1,0,0] [0],.land 527 2503 4 0],[0,1,-7,10985899345870612]⟩
def localLedger : Ledger := fun key => if key = (527,2503,4,0) then some [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10985899345870612,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2503S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2521S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,35741144040820480,6,7,1,4,5,0,2,2,1,4,1,1,4,1,0,0,36316449997107456,6,7,1,8,5,0,2,0] [0],.land 527 2521 9 0,.corner [1,72057594037927936,6,0,2,7,1,11,4,0] [0]],[0,1,-7,10865973171537348,2,-5,10084415609899712]⟩
def localLedger : Ledger := fun key => if key = (527,2521,9,0) then some [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10084415609899712),(-13598483966856393,-12238635570170754),(10865973171537348,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2521S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2521S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,35741144040820480,6,7,1,4,5,0,2,2,1,4,1,1,4,1,0,0,36316449997107456,6,7,1,8,5,0,2,0] [0],.land 527 2521 10 0,.corner [1,72057594037927936,8,9,0,2,7,1,11,4,12,1,3,0] [0]],[0,1,-7,10914998996792933,2,-5,9833901619619332]⟩
def localLedger : Ledger := fun key => if key = (527,2521,10,0) then some [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9833901619619332),(-13598483966856393,-12238635570170754),(10914998996792933,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2521S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2521S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2521 12 0,.corner [1,72057594037927936,6,0,2,7,1,11,4,0] [0]],[0,1,-5,10099963476965275]⟩
def localLedger : Ledger := fun key => if key = (527,2521,12,0) then some [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10099963476965275),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2521S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2525S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18357953355256130),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0],.corner [1,72057594037927936,7,2,10,1,8,4,5,0,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,5,2,10,1,8,4,0] [0],.corner [1,72057594037927936,6,2,10,1,8,5,0,0] [0],.corner [2,71328117157611008,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0,729476880316928,6,2,7,1,4,5,0,2,2,5,1,1,4,1,0,0] [8,5,0,0,0],.corner [2,71328117157611008,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0,729476880316928,6,2,7,1,4,5,0,2,2,5,1,1,4,1,0,0] [0],.corner [2,71328117157611008,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0,729476880316928,6,2,7,1,4,5,0,2,2,5,1,1,4,1,0,0] [1,8,5,0,0,0,0]],[0,1,2,-6,-12918559768513574,3,-7,13992684042240130,4,-4,-18867896504013245,5,-4,-18697915454427540,6,-1,5895198126690366,-3,1768559438007110]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2525S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2525S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18357953355256130),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,10,1,8,5,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [2,71328117157611008,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0,729476880316928,6,2,7,1,4,5,0,2,2,5,1,1,4,1,0,0] [8,5,0,0,0],.corner [2,71328117157611008,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0,729476880316928,6,2,7,1,4,5,0,2,2,5,1,1,4,1,0,0] [0],.corner [2,71328117157611008,7,0,2,7,1,8,4,5,2,0,3,1,1,2,1,0,0,729476880316928,6,2,7,1,4,5,0,2,2,5,1,1,4,1,0,0] [1,8,5,0,0,0,0]],[0,1,1,-6,-12918559768513574,0,-7,13992684042240130,2,-4,-18867896504013245,3,-4,-18697915454427540,4,-1,5895198126690366,-3,1768559438007110]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2525S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0031 : List (Ledger × CropRoute.Packet × Box) := [(P527L2493S7O0.localLedger,P527L2493S7O0.packet,P527L2493S7O0.box),(P527L2493S8O0.localLedger,P527L2493S8O0.packet,P527L2493S8O0.box),(P527L2499S0O0.localLedger,P527L2499S0O0.packet,P527L2499S0O0.box),(P527L2499S3O0.localLedger,P527L2499S3O0.packet,P527L2499S3O0.box),(P527L2499S6O0.localLedger,P527L2499S6O0.packet,P527L2499S6O0.box),(P527L2499S7O0.localLedger,P527L2499S7O0.packet,P527L2499S7O0.box),(P527L2503S0O0.localLedger,P527L2503S0O0.packet,P527L2503S0O0.box),(P527L2503S1O0.localLedger,P527L2503S1O0.packet,P527L2503S1O0.box),(P527L2503S2O0.localLedger,P527L2503S2O0.packet,P527L2503S2O0.box),(P527L2503S3O0.localLedger,P527L2503S3O0.packet,P527L2503S3O0.box),(P527L2503S4O0.localLedger,P527L2503S4O0.packet,P527L2503S4O0.box),(P527L2521S9O0.localLedger,P527L2521S9O0.packet,P527L2521S9O0.box),(P527L2521S10O0.localLedger,P527L2521S10O0.packet,P527L2521S10O0.box),(P527L2521S12O0.localLedger,P527L2521S12O0.packet,P527L2521S12O0.box),(P527L2525S0O0.localLedger,P527L2525S0O0.packet,P527L2525S0O0.box),(P527L2525S1O0.localLedger,P527L2525S1O0.packet,P527L2525S1O0.box)]
private theorem batchOK_Part0527Block0031 : CropRoute.batchPackets batchRows_Part0527Block0031 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2493S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2493S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2493S8O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2499S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2499S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2499S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2499S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2499S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2503S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2503S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2503S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2503S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2503S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2503S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2521S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2521S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2521S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2521S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2521S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2521S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2525S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2525S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2525S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0031 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0031 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2525S1O0
