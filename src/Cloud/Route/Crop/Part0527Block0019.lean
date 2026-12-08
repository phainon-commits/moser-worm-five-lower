import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2232S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8341792409797000,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,7,1,5,0] [0],.land 527 2232 0 0,.corner [1,72057594037927936,7,0,2,10,1,8,4,5,0] [0]],[0,0,1,-9,1229272290097554,0,-7,13966898232213659,-6,-15779715256684506,2,-4,-16851213121180374]⟩
def localLedger : Ledger := fun key => if key = (527,2232,0,0) then some [(4716158501352293,5895198126690366),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16851213121180374),(8341792409797000,8610882487532388),(-15779715256684506,-13598483966856393),(12916323731298582,13966898232213659),(-5439393586742557,-2719696793371279),(1229272290097554,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2232S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2232S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,22196286484396288,5,0,2,1,11,5,0,49861307553531648,5,0,2,7,1,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2232S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2232S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,11,5,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2232S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-20737688049455998,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,9,7,1,11,4,0,2,2,5,1,1,1,1,0,0] [0],.land 527 2237 0 0,.corner [1,72057594037927936,6,2,9,7,1,11,4,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,11148047667430400,2,-5,10104893657549350]⟩
def localLedger : Ledger := fun key => if key = (527,2237,0,0) then some [(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-20737688049455998,-20397725950284588),(8610882487532388,10104893657549350),(-16318180760227671,-14958332363542032),(11148047667430400,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2237S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2237 1 0,.corner [1,72057594037927936,5,2,7,1,11,4,0] [0]],[0,1,-5,10574006609134771]⟩
def localLedger : Ledger := fun key => if key = (527,2237,1,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10574006609134771),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2237S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2237 2 0,.corner [1,72057594037927936,6,2,7,1,11,4,9,1,1,0] [0]],[0,1,-5,10574006609134771]⟩
def localLedger : Ledger := fun key => if key = (527,2237,2,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10574006609134771),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2237S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,7,1,11,4,0] [0],.land 527 2237 3 0],[0,1,-7,11044086573632179,0,-5,9773636971421651]⟩
def localLedger : Ledger := fun key => if key = (527,2237,3,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,9773636971421651),(-16318180760227671,-13598483966856393),(11044086573632179,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2237S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [3,29473193215324416,4,2,7,1,5,0,29376576013447680,5,2,7,1,8,5,0,13207824809155840,5,2,7,1,4,5,0] [0],.corner [1,72057594037927936,5,2,10,1,5,4,0] [0],.land 527 2238 0 0,.corner [3,29473193215324416,4,2,7,1,5,0,29376576013447680,5,2,7,1,8,5,0,13207824809155840,5,2,7,1,4,5,0] [4,0,1,0,2,0,8,0,0],.corner [3,36028797018964224,5,2,7,1,4,5,0,20843498613203456,5,2,10,1,5,4,0,15185298405760256,5,2,10,1,8,4,0] [0]],[0,1,2,-9,592231277334564,3,-7,13612396486825265,4,-5,10471979541160528,-5,8627928431978000]⟩
def localLedger : Ledger := fun key => if key = (527,2238,0,0) then some [(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8627928431978000,10471979541160528),(-14958332363542032,-13598483966856393),(12916323731298582,13612396486825265),(-5439393586742557,-2719696793371279),(592231277334564,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2238S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [3,29473193215324416,4,2,7,1,5,0,29376576013447680,5,2,7,1,8,5,0,13207824809155840,5,2,7,1,4,5,0] [4,0,1,0,2,0,0],.land 527 2238 1 0,.corner [1,72057594037927936,4,2,7,1,5,0] [0],.corner [3,7083545296844288,5,2,10,1,8,5,0,41365333507489536,5,2,7,1,4,5,0,23608715233594112,4,2,10,1,5,0] [0],.corner [3,29473193215324416,4,2,7,1,5,0,29376576013447680,5,2,7,1,8,5,0,13207824809155840,5,2,7,1,4,5,0] [0],.corner [1,72057594037927936,5,2,7,10,1,5,0] [0],.corner [1,72057594037927936,5,2,10,1,8,5,0] [0],.corner [1,72057594037927936,6,2,7,10,1,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,246467956375149,0,-7,13436068671910694,2,3,4,4,4,5,6,-7,13992684042240130,-1,8842797190035550,-4,-20567706999870293,-1,8253277377366513,4,4,4,7,6,-7,13992684042240130,-1,8842797190035550,-4,-20567706999870293,-1,8253277377366513,-8,-4079545190056918,-3,5305678314021330,-2,313035020527258482,-5,10316410077936403]⟩
def localLedger : Ledger := fun key => if key = (527,2238,1,0) then some [(7074237752028440,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(8610882487532388,10316410077936403),(-16318180760227671,-14958332363542032),(12916323731298582,13436068671910694),(-5439393586742557,-2719696793371279),(246467956375149,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2238S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 2238 4 0,.corner [1,72057594037927936,6,2,10,1,11,8,5,0] [0]],[0,1,-7,14124878021958353]⟩
def localLedger : Ledger := fun key => if key = (527,2238,4,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14124878021958353),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2238S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 2238 7 0,.corner [1,72057594037927936,5,2,9,1,11,5,0] [0]],[0,1,-7,14707821795997369]⟩
def localLedger : Ledger := fun key => if key = (527,2238,7,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14707821795997369),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2238S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2238 9 0,.corner [1,72057594037927936,5,2,1,11,8,5,0] [0]],[0,1,-7,16321256898917150]⟩
def localLedger : Ledger := fun key => if key = (527,2238,9,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16321256898917150),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2238S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2238 12 0,.corner [1,72057594037927936,4,2,1,11,5,0] [0]],[0,1,-7,16321256898917150]⟩
def localLedger : Ledger := fun key => if key = (527,2238,12,0) then some [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16321256898917150),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2238S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2241S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(8253277377366513,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2241 0 0,.corner [1,72057594037927936,7,2,0,7,10,1,11,4,2,1,5,1,1,7,1,0,0] [0]],[0,1,-5,12768519914983926]⟩
def localLedger : Ledger := fun key => if key = (527,2241,0,0) then some [(8253277377366513,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-20737688049455998,-20397725950284588),(10763603109415485,12768519914983926),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2241S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2241S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(8253277377366513,9432317002704587),(311266461089251372,313035020527258482),(0,3537118876014220),(-20737688049455998,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2241 1 0,.corner [1,72057594037927936,6,2,0,7,10,1,4,1,5,0] [0]],[0,1,-5,12352749759112903]⟩
def localLedger : Ledger := fun key => if key = (527,2241,1,0) then some [(8253277377366513,9432317002704587),(311266461089251372,313035020527258482),(0,3537118876014220),(-20737688049455998,-20397725950284588),(10763603109415485,12352749759112903),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2241S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2241S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2241 2 0,.corner [1,72057594037927936,5,2,7,1,8,5,0] [0]],[0,1,-7,16803382010833939]⟩
def localLedger : Ledger := fun key => if key = (527,2241,2,0) then some [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16803382010833939),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2241S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0019 : List (Ledger × CropRoute.Packet × Box) := [(P527L2232S0O0.localLedger,P527L2232S0O0.packet,P527L2232S0O0.box),(P527L2232S3O0.localLedger,P527L2232S3O0.packet,P527L2232S3O0.box),(P527L2232S5O0.localLedger,P527L2232S5O0.packet,P527L2232S5O0.box),(P527L2237S0O0.localLedger,P527L2237S0O0.packet,P527L2237S0O0.box),(P527L2237S1O0.localLedger,P527L2237S1O0.packet,P527L2237S1O0.box),(P527L2237S2O0.localLedger,P527L2237S2O0.packet,P527L2237S2O0.box),(P527L2237S3O0.localLedger,P527L2237S3O0.packet,P527L2237S3O0.box),(P527L2238S0O0.localLedger,P527L2238S0O0.packet,P527L2238S0O0.box),(P527L2238S1O0.localLedger,P527L2238S1O0.packet,P527L2238S1O0.box),(P527L2238S4O0.localLedger,P527L2238S4O0.packet,P527L2238S4O0.box),(P527L2238S7O0.localLedger,P527L2238S7O0.packet,P527L2238S7O0.box),(P527L2238S9O0.localLedger,P527L2238S9O0.packet,P527L2238S9O0.box),(P527L2238S12O0.localLedger,P527L2238S12O0.packet,P527L2238S12O0.box),(P527L2241S0O0.localLedger,P527L2241S0O0.packet,P527L2241S0O0.box),(P527L2241S1O0.localLedger,P527L2241S1O0.packet,P527L2241S1O0.box),(P527L2241S2O0.localLedger,P527L2241S2O0.packet,P527L2241S2O0.box)]
private theorem batchOK_Part0527Block0019 : CropRoute.batchPackets batchRows_Part0527Block0019 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2232S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2232S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2232S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2232S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2232S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2232S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2237S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2237S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2237S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2237S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2237S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2238S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2238S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2238S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2238S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2238S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2238S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2238S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2241S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2241S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2241S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2241S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2241S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0019 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0019 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2241S2O0
