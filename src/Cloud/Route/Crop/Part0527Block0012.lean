import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L829S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,11,5,12,2,1,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,2,3,1,5,6,9,1,1,0] [2,0,6,0,0],.corner [1,72057594037927936,6,2,3,10,1,5,9,2,0,3,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,2,3,1,11,5,9,1,1,0] [0],.corner [1,72057594037927936,7,2,3,10,1,11,5,9,2,0,3,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,2,3,1,5,6,9,1,1,0] [0],.corner [1,72057594037927936,7,2,3,10,1,5,6,9,2,1,4,1,1,10,1,0,0] [2,0,6,0,0],.corner [1,72057594037927936,7,2,3,1,11,5,6,9,1,1,0] [0],.corner [1,72057594037927936,7,2,3,10,1,11,5,6,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,5,2,3,1,5,6,0] [0],.corner [1,72057594037927936,8,2,3,10,1,11,5,6,9,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,2,3,10,1,5,9,2,0,3,1,1,3,1,0,0] [2,0,6,0,0],.corner [1,72057594037927936,5,9,2,10,1,5,0] [0],.corner [1,72057594037927936,7,2,3,10,1,11,5,9,2,0,4,1,1,3,1,0,0] [0],.corner [1,72057594037927936,6,2,10,1,11,5,9,2,0,3,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,2,3,10,1,5,6,9,2,1,4,1,1,10,1,0,0] [0]],[0,1,0,0,2,3,0,3,4,-5,2152720621883097,5,-7,10763603109415485,0,-9,1614540466412322,-8,-5779355685913967,-1,2358079250676146,-9,1076360310941548,-8,-6119317785085377,0,-9,2152720621883097,-2,313919300246262037,0,-3,7958517471031995,-6,-19037877553598949,-2,313035020527258482,0,-3,8842797190035550,0,-3,10611356628042660,0,0,0,6,0,7,8,-5,2152720621883097,9,-7,10763603109415485,0,-9,1614540466412322,-8,-5779355685913967,0,10,0,-9,1614540466412322,-8,-5779355685913967,-1,7074237752028440,-9,1076360310941548,-8,-6119317785085377,0,-9,2152720621883097,-2,313919300246262037,0,-3,7958517471031995,0,0,11,12,-1,7074237752028440,0,3,13,-5,2152720621883097,5,-7,10763603109415485,0,-9,1614540466412322,-8,-5779355685913967,0,14,15,-7,10763603109415485,0,-9,1614540466412322,-8,-5779355685913967,-1,7074237752028440,-9,1076360310941548,-8,-6119317785085377,0,-9,2152720621883097,-2,313919300246262037,0,-3,7958517471031995,-6,-19037877553598949,-2,313035020527258482,0,-3,8842797190035550,0,-3,10611356628042660,-1,4716158501352293]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L829S1O0
namespace FifthStrict.CloudRoute.Crop.P527L829S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 829 2 0,.corner [1,72057594037927936,7,9,2,3,1,11,5,6,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,12704880809657449]⟩
def localLedger : Ledger := fun key => if key = (527,829,2,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12704880809657449),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S2O0
namespace FifthStrict.CloudRoute.Crop.P527L829S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 829 5 0,.corner [1,72057594037927936,4,2,1,5,6,0] [0]],[0,1,-7,15815460146782960]⟩
def localLedger : Ledger := fun key => if key = (527,829,5,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15815460146782960),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S5O0
namespace FifthStrict.CloudRoute.Crop.P527L829S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 829 6 0,.corner [1,72057594037927936,5,9,2,3,1,5,0] [0]],[0,1,-7,17010922293181979]⟩
def localLedger : Ledger := fun key => if key = (527,829,6,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17010922293181979),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S6O0
namespace FifthStrict.CloudRoute.Crop.P527L829S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,11,5,12,1,2,0] [0],.land 527 829 7 0],[0,1,-5,555522256627882]⟩
def localLedger : Ledger := fun key => if key = (527,829,7,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(555522256627882,4305441243766194),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S7O0
namespace FifthStrict.CloudRoute.Crop.P527L829S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,11,5,12,1,2,0] [0],.land 527 829 8 0],[0,1,-5,555523697779763]⟩
def localLedger : Ledger := fun key => if key = (527,829,8,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(555523697779763,4305441243766194),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S8O0
namespace FifthStrict.CloudRoute.Crop.P527L829S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,1,11,8,5,12,2,2,6,1,1,1,1,0,0] [0],.land 527 829 11 0,.corner [1,72057594037927936,6,9,2,3,1,8,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-7,17086912070126557,-5,4554834017883343]⟩
def localLedger : Ledger := fun key => if key = (527,829,11,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4554834017883343,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17086912070126557),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S11O0
namespace FifthStrict.CloudRoute.Crop.P527L829S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,8,5,12,2,2,5,1,1,1,1,0,0] [0],.land 527 829 12 0],[0,1,0,-7,17156736599325249,-5,4552603114771929]⟩
def localLedger : Ledger := fun key => if key = (527,829,12,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4552603114771929,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17156736599325249),(-6799241983428197,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L829S12O0
namespace FifthStrict.CloudRoute.Crop.P527L966S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-7479166181771017,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 966 0 0,.corner [1,72057594037927936,6,9,3,10,1,8,5,1,4,0] [0]],[0,1,-7,15012005002893137]⟩
def localLedger : Ledger := fun key => if key = (527,966,0,0) then some [(0,4716158501352293),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(12916323731298582,15012005002893137),(-7479166181771017,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L966S0O0
namespace FifthStrict.CloudRoute.Crop.P527L966S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,12,1,1,0] [0],.land 527 966 1 0,.corner [1,72057594037927936,6,9,7,1,4,5,12,1,3,0] [0]],[0,1,-7,11563322787630382,2,-5,8095863804513226]⟩
def localLedger : Ledger := fun key => if key = (527,966,1,0) then some [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8095863804513226),(-17678029156913310,-16318180760227671),(11563322787630382,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L966S1O0
namespace FifthStrict.CloudRoute.Crop.P527L971S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,7,1,4,5,12,1,1,0] [0],.land 527 971 1 0],[0,1,-7,10777473475691846]⟩
def localLedger : Ledger := fun key => if key = (527,971,1,0) then some [(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P527L971S1O0
namespace FifthStrict.CloudRoute.Crop.P527L971S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.land 527 971 2 0,.corner [1,72057594037927936,5,9,1,8,5,12,0] [0]],[0,1,-7,14398696879302479]⟩
def localLedger : Ledger := fun key => if key = (527,971,2,0) then some [(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14398696879302479),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P527L971S2O0
namespace FifthStrict.CloudRoute.Crop.P527L971S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.land 527 971 3 0,.corner [1,72057594037927936,5,9,1,8,5,12,0] [0]],[0,1,-7,14398641394955070]⟩
def localLedger : Ledger := fun key => if key = (527,971,3,0) then some [(0,9432317002704587),(316572139403272702,318340698841279812),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,14398641394955070),(-7479166181771017,-6799241983428197),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P527L971S3O0
namespace FifthStrict.CloudRoute.Crop.P527L976S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.land 527 976 0 0,.corner [1,72057594037927936,8,9,2,3,1,8,4,5,12,2,1,5,1,1,3,1,0,0] [0],.corner [1,72057594037927936,7,9,10,1,8,4,5,12,2,0,3,1,1,10,1,0,0] [0]],[0,1,-7,14289107366833956,2,-5,8562901497390354]⟩
def localLedger : Ledger := fun key => if key = (527,976,0,0) then some [(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P527L976S0O0
namespace FifthStrict.CloudRoute.Crop.P527L1211S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 1211 0 0,.corner [1,72057594037927936,7,9,7,10,1,4,5,2,2,3,5,1,1,4,1,0,2,0,3,1,1,2,1,0,0] [0]],[0,1,-5,10644700152917561]⟩
def localLedger : Ledger := fun key => if key = (527,1211,0,0) then some [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10644700152917561),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L1211S0O0
namespace FifthStrict.CloudRoute.Crop.P527L1211S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,7,1,4,5,0] [0],.land 527 1211 1 0],[0,1,-7,11810044386736545,0,-5,10074354928620136]⟩
def localLedger : Ledger := fun key => if key = (527,1211,1,0) then some [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10074354928620136),(-19037877553598949,-16318180760227671),(11810044386736545,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L1211S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0012 : List (Ledger × CropRoute.Packet × Box) := [(P527L829S1O0.localLedger,P527L829S1O0.packet,P527L829S1O0.box),(P527L829S2O0.localLedger,P527L829S2O0.packet,P527L829S2O0.box),(P527L829S5O0.localLedger,P527L829S5O0.packet,P527L829S5O0.box),(P527L829S6O0.localLedger,P527L829S6O0.packet,P527L829S6O0.box),(P527L829S7O0.localLedger,P527L829S7O0.packet,P527L829S7O0.box),(P527L829S8O0.localLedger,P527L829S8O0.packet,P527L829S8O0.box),(P527L829S11O0.localLedger,P527L829S11O0.packet,P527L829S11O0.box),(P527L829S12O0.localLedger,P527L829S12O0.packet,P527L829S12O0.box),(P527L966S0O0.localLedger,P527L966S0O0.packet,P527L966S0O0.box),(P527L966S1O0.localLedger,P527L966S1O0.packet,P527L966S1O0.box),(P527L971S1O0.localLedger,P527L971S1O0.packet,P527L971S1O0.box),(P527L971S2O0.localLedger,P527L971S2O0.packet,P527L971S2O0.box),(P527L971S3O0.localLedger,P527L971S3O0.packet,P527L971S3O0.box),(P527L976S0O0.localLedger,P527L976S0O0.packet,P527L976S0O0.box),(P527L1211S0O0.localLedger,P527L1211S0O0.packet,P527L1211S0O0.box),(P527L1211S1O0.localLedger,P527L1211S1O0.packet,P527L1211S1O0.box)]
private theorem batchOK_Part0527Block0012 : CropRoute.batchPackets batchRows_Part0527Block0012 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L829S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S1O0
namespace FifthStrict.CloudRoute.Crop.P527L829S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S2O0
namespace FifthStrict.CloudRoute.Crop.P527L829S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S5O0
namespace FifthStrict.CloudRoute.Crop.P527L829S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S6O0
namespace FifthStrict.CloudRoute.Crop.P527L829S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S7O0
namespace FifthStrict.CloudRoute.Crop.P527L829S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S8O0
namespace FifthStrict.CloudRoute.Crop.P527L829S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S11O0
namespace FifthStrict.CloudRoute.Crop.P527L829S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L829S12O0
namespace FifthStrict.CloudRoute.Crop.P527L966S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L966S0O0
namespace FifthStrict.CloudRoute.Crop.P527L966S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L966S1O0
namespace FifthStrict.CloudRoute.Crop.P527L971S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L971S1O0
namespace FifthStrict.CloudRoute.Crop.P527L971S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L971S2O0
namespace FifthStrict.CloudRoute.Crop.P527L971S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L971S3O0
namespace FifthStrict.CloudRoute.Crop.P527L976S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L976S0O0
namespace FifthStrict.CloudRoute.Crop.P527L1211S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L1211S0O0
namespace FifthStrict.CloudRoute.Crop.P527L1211S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0012 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0012 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L1211S1O0
