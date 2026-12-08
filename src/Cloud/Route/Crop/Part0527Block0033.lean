import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2554S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,1,11,5,9,0] [0],.corner [1,72057594037927936,4,0,1,11,5,0] [0]],[0,1,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2554S25O0
namespace FifthStrict.CloudRoute.Crop.P527L2563S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2563 1 0,.corner [1,72057594037927936,5,9,1,11,4,5,0] [0]],[0,1,-5,12355350317681731]⟩
def localLedger : Ledger := fun key => if key = (527,2563,1,0) then some [(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(10763603109415485,12355350317681731),(-16318180760227671,-13598483966856393),(16145404664123228,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2563S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,0] [0],.land 527 2577 0 0,.corner [1,72057594037927936,8,0,2,7,10,1,4,5,9,2,0,4,1,1,2,1,0,0] [0]],[0,1,-9,2559613282168647,2,-5,9980448751493968]⟩
def localLedger : Ledger := fun key => if key = (527,2577,0,0) then some [(4716158501352293,5895198126690366),(313035020527258482,313919300246262037),(0,3537118876014220),(-17678029156913310,-16998104958570491),(8610882487532388,9980448751493968),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2559613282168647,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2577S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2577 1 0,.corner [1,72057594037927936,8,0,2,7,10,1,11,4,5,2,1,5,1,1,7,1,0,0] [0]],[0,1,-5,10689789471810854]⟩
def localLedger : Ledger := fun key => if key = (527,2577,1,0) then some [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10689789471810854),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2577S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 2577 3 0,.corner [1,72057594037927936,7,0,9,7,10,1,4,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,10614520270806655]⟩
def localLedger : Ledger := fun key => if key = (527,2577,3,0) then some [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10614520270806655),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2577S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2577 5 0,.corner [1,72057594037927936,8,0,9,2,7,1,11,4,5,2,3,7,1,1,1,1,0,0] [0]],[0,1,-5,10689779383747688]⟩
def localLedger : Ledger := fun key => if key = (527,2577,5,0) then some [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10689779383747688),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2577S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,17221764975064777),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2605 0 0,.corner [1,72057594037927936,5,0,10,1,8,5,0] [0]],[0,1,-7,16431776674924702]⟩
def localLedger : Ledger := fun key => if key = (527,2605,0,0) then some [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,16431776674924702),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2605S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2605 1 0,.corner [1,72057594037927936,5,9,0,1,8,5,0] [0]],[0,1,-7,16431808380266079]⟩
def localLedger : Ledger := fun key => if key = (527,2605,1,0) then some [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,16431808380266079),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2605S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,1,11,8,5,0] [0],.land 527 2605 5 0,.corner [2,47025230189079040,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,25032363848848896,5,0,7,1,4,5,0] [0]],[0,1,2,-7,16122830461063027,-5,9619303295935276]⟩
def localLedger : Ledger := fun key => if key = (527,2605,5,0) then some [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(9619303295935276,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,16122830461063027),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2605S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(10763603109415485,12916323731298582),(-12238635570170754,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2605 6 0,.corner [1,72057594037927936,5,0,9,1,8,5,0] [0]],[0,1,-7,16885809413229865]⟩
def localLedger : Ledger := fun key => if key = (527,2605,6,0) then some [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(10763603109415485,12916323731298582),(-12238635570170754,-10878787173485114),(15069044353181679,16885809413229865),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2605S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,10,1,8,4,5,2,0,3,1,1,10,1,0,0] [0],.land 527 2613 6 0,.corner [1,72057594037927936,5,2,10,1,8,5,0] [0]],[0,1,-9,2723681218033605,2,-7,16419575162526260]⟩
def localLedger : Ledger := fun key => if key = (527,2613,6,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,16419575162526260),(-5439393586742557,-2719696793371279),(2723681218033605,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,10,1,8,5,0] [0],.land 527 2613 7 0],[0,1,-9,3039035513733074,0,-7,16011231982872726]⟩
def localLedger : Ledger := fun key => if key = (527,2613,7,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,16011231982872726),(-5439393586742557,-2719696793371279),(3039035513733074,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,9,10,1,11,4,5,2,0,3,1,1,9,1,0,0] [0],.land 527 2613 12 0,.corner [1,72057594037927936,5,2,9,1,11,4,0] [0]],[0,1,-9,489867700396164,2,-5,12764087652374653]⟩
def localLedger : Ledger := fun key => if key = (527,2613,12,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2613 22 0,.corner [1,72057594037927936,5,2,1,11,8,5,0] [0]],[0,1,-7,17207448572281322]⟩
def localLedger : Ledger := fun key => if key = (527,2613,22,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17207448572281322),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S22O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 527 2613 24 0,.corner [1,72057594037927936,6,2,7,1,11,5,9,1,3,0] [0],.corner [4,14823987284129792,6,1,8,4,5,2,7,2,1,4,1,1,4,1,0,0,38680872260393984,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1080291693252608,5,2,7,1,8,4,0,17472442800151552,5,2,7,1,4,5,0] [8,4,0,1,0,2,0,0,0]],[0,1,-9,8609542936859224,2,-7,16600902333315183]⟩
def localLedger : Ledger := fun key => if key = (527,2613,24,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,16600902333315183),(-5439393586742557,-2719696793371279),(6458161865649291,8609542936859224)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S24O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [3,34229235038584064,5,2,1,11,5,9,0,37549831179522816,5,2,7,1,4,5,0,278527819821056,4,2,1,11,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2613S25O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0033 : List (Ledger × CropRoute.Packet × Box) := [(P527L2554S25O0.localLedger,P527L2554S25O0.packet,P527L2554S25O0.box),(P527L2563S1O0.localLedger,P527L2563S1O0.packet,P527L2563S1O0.box),(P527L2577S0O0.localLedger,P527L2577S0O0.packet,P527L2577S0O0.box),(P527L2577S1O0.localLedger,P527L2577S1O0.packet,P527L2577S1O0.box),(P527L2577S3O0.localLedger,P527L2577S3O0.packet,P527L2577S3O0.box),(P527L2577S5O0.localLedger,P527L2577S5O0.packet,P527L2577S5O0.box),(P527L2605S0O0.localLedger,P527L2605S0O0.packet,P527L2605S0O0.box),(P527L2605S1O0.localLedger,P527L2605S1O0.packet,P527L2605S1O0.box),(P527L2605S5O0.localLedger,P527L2605S5O0.packet,P527L2605S5O0.box),(P527L2605S6O0.localLedger,P527L2605S6O0.packet,P527L2605S6O0.box),(P527L2613S6O0.localLedger,P527L2613S6O0.packet,P527L2613S6O0.box),(P527L2613S7O0.localLedger,P527L2613S7O0.packet,P527L2613S7O0.box),(P527L2613S12O0.localLedger,P527L2613S12O0.packet,P527L2613S12O0.box),(P527L2613S22O0.localLedger,P527L2613S22O0.packet,P527L2613S22O0.box),(P527L2613S24O0.localLedger,P527L2613S24O0.packet,P527L2613S24O0.box),(P527L2613S25O0.localLedger,P527L2613S25O0.packet,P527L2613S25O0.box)]
private theorem batchOK_Part0527Block0033 : CropRoute.batchPackets batchRows_Part0527Block0033 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2554S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2554S25O0
namespace FifthStrict.CloudRoute.Crop.P527L2563S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2563S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2577S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2577S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2577S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2577S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2577S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2605S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2605S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2605S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2605S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2605S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S22O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S24O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S24O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0033 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0033 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S25O0
