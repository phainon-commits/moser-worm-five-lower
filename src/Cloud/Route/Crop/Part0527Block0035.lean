import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,4,0] [0],.land 527 2627 1 0,.corner [4,38509000652140800,6,1,8,5,0,2,7,2,2,5,1,1,0,1,0,0,17317564580480512,5,2,7,1,4,5,0,11581154009220864,6,7,1,8,4,5,0,2,2,5,1,1,4,1,0,0,4649874796085760,6,7,1,8,4,5,2,2,2,5,1,1,4,1,0,0] [0]],[0,1,-9,369788043387600,2,-7,14449552967446627]⟩
def localLedger : Ledger := fun key => if key = (527,2627,1,0) then some [(0,4716158501352293),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,14449552967446627),(-5439393586742557,-2719696793371279),(369788043387600,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2627S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [5,43957786561621248,6,1,8,5,0,2,7,2,2,5,1,1,0,1,0,0,7024392254195456,6,7,1,8,4,5,0,2,2,5,1,1,4,1,0,0,2436869288072704,5,0,2,7,1,4,0,1091179452870656,5,0,7,1,4,5,0,17547366481167872,5,2,7,1,4,5,0] [8,4,0,0,0],.corner [5,43957786561621248,6,1,8,5,0,2,7,2,2,5,1,1,0,1,0,0,7024392254195456,6,7,1,8,4,5,0,2,2,5,1,1,4,1,0,0,2436869288072704,5,0,2,7,1,4,0,1091179452870656,5,0,7,1,4,5,0,17547366481167872,5,2,7,1,4,5,0] [0],.land 527 2631 0 0,.corner [5,43957786561621248,6,1,8,5,0,2,7,2,2,5,1,1,0,1,0,0,7024392254195456,6,7,1,8,4,5,0,2,2,5,1,1,4,1,0,0,2436869288072704,5,0,2,7,1,4,0,1091179452870656,5,0,7,1,4,5,0,17547366481167872,5,2,7,1,4,5,0] [8,0,0]],[0,1,1,2,-9,1300323239546772,1,-7,14890377548764638,-7,14307251469012705,-6,-16203557304239658,1,-5,11436742094487717,3,-4,-17775076504707575]⟩
def localLedger : Ledger := fun key => if key = (527,2631,0,0) then some [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17775076504707575),(10763603109415485,11436742094487717),(-16203557304239658,-14958332363542032),(14307251469012705,14890377548764638),(-4079545190056918,-2719696793371279),(1300323239546772,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,9,7,10,1,4,5,2,3,7,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,5,0] [0],.land 527 2631 1 0,.corner [1,72057594037927936,6,0,9,10,1,4,5,1,4,0] [0]],[0,1,2,-9,1159873621279626,-7,14294448996279986,3,-5,11550818633336981]⟩
def localLedger : Ledger := fun key => if key = (527,2631,1,0) then some [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11550818633336981),(-16318180760227671,-14958332363542032),(14294448996279986,15069044353181679),(-4079545190056918,-2719696793371279),(1159873621279626,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [5,43957786561621248,6,1,8,5,0,2,7,2,2,5,1,1,0,1,0,0,7024392254195456,6,7,1,8,4,5,0,2,2,5,1,1,4,1,0,0,2436869288072704,5,0,2,7,1,4,0,1091179452870656,5,0,7,1,4,5,0,17547366481167872,5,2,7,1,4,5,0] [8,5,4,0,0,0,0],.corner [5,43957786561621248,6,1,8,5,0,2,7,2,2,5,1,1,0,1,0,0,7024392254195456,6,7,1,8,4,5,0,2,2,5,1,1,4,1,0,0,2436869288072704,5,0,2,7,1,4,0,1091179452870656,5,0,7,1,4,5,0,17547366481167872,5,2,7,1,4,5,0] [0],.land 527 2631 2 0],[0,1,2,-9,1147472509345698,-7,14254068641157072,1,-5,11571321180568593]⟩
def localLedger : Ledger := fun key => if key = (527,2631,2,0) then some [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11571321180568593),(-16318180760227671,-14958332363542032),(14254068641157072,15069044353181679),(-5439393586742557,-4079545190056918),(1147472509345698,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,10,1,4,5,0,2,1,4,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,9,10,1,4,5,0,2,2,5,1,1,4,1,0,0] [0],.land 527 2631 3 0,.corner [1,72057594037927936,6,9,10,1,4,5,0,2,1,4,1,1,1,1,0,0] [0]],[0,1,2,-9,1119968125701421,-7,14242462324485383,3,-5,11585658480054320]⟩
def localLedger : Ledger := fun key => if key = (527,2631,3,0) then some [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11585658480054320),(-16318180760227671,-14958332363542032),(14242462324485383,15069044353181679),(-5439393586742557,-4079545190056918),(1119968125701421,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [0],.land 527 2631 4 0,.corner [1,72057594037927936,6,0,9,10,1,4,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,13001825831232107,2,-5,12856408562431986]⟩
def localLedger : Ledger := fun key => if key = (527,2631,4,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12856408562431986),(-14958332363542032,-13598483966856393),(13001825831232107,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,7,10,1,4,5,9,2,2,6,1,1,10,1,0,0] [0],.land 527 2631 5 0,.corner [1,72057594037927936,7,0,7,10,1,4,5,9,2,0,3,1,1,7,1,0,0] [0]],[0,1,-7,13229007572563005,2,-5,12559371307136959]⟩
def localLedger : Ledger := fun key => if key = (527,2631,5,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12559371307136959),(-16318180760227671,-14958332363542032),(13229007572563005,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,5,2,0,3,1,1,9,1,0,0] [0],.land 527 2631 9 0,.corner [1,72057594037927936,6,0,9,10,1,4,5,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,-9,148660581107768,-7,13186403520088080,3,-5,12752281015591538]⟩
def localLedger : Ledger := fun key => if key = (527,2631,9,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12752281015591538),(-16318180760227671,-13598483966856393),(13186403520088080,15069044353181679),(-2719696793371279,-1359848396685640),(148660581107768,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,4,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,5,0] [0],.land 527 2631 13 0,.corner [1,72057594037927936,6,0,9,10,1,4,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-9,448787666035142,-7,13484158469019725,3,-5,12581451195102061]⟩
def localLedger : Ledger := fun key => if key = (527,2631,13,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12581451195102061),(-16318180760227671,-14958332363542032),(13484158469019725,15069044353181679),(-5439393586742557,-2719696793371279),(448787666035142,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2631S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,0,10,1,5,0] [0],.land 527 2632 0 0,.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,3116196226580768,2,-5,12477338059780420]⟩
def localLedger : Ledger := fun key => if key = (527,2632,0,0) then some [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12477338059780420),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(3116196226580768,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2632S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2632 3 0,.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-7,16560077382837054]⟩
def localLedger : Ledger := fun key => if key = (527,2632,3,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16560077382837054),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2632S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,1,11,4,5,0] [0],.land 527 2632 4 0,.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0],.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [6,8,5,0,0,0,0]],[0,1,2,-9,3182795457870324,2,-7,15145223641598578,-6,-14555610216655411,3,-5,11911995073661109]⟩
def localLedger : Ledger := fun key => if key = (527,2632,4,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,11911995073661109),(-14555610216655411,-13598483966856393),(15069044353181679,15145223641598578),(-1359848396685640,0),(2152720621883097,3182795457870324)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2632S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2632 5 0,.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-7,17180919848460318]⟩
def localLedger : Ledger := fun key => if key = (527,2632,5,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17180919848460318),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2632S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2632 6 0,.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-7,17187548426535867]⟩
def localLedger : Ledger := fun key => if key = (527,2632,6,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17187548426535867),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2632S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2632 7 0,.corner [1,72057594037927936,5,0,2,1,11,4,0] [0],.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [0],.corner [2,35975852911458048,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,36081741126469888,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0] [6,8,0,0,0]],[0,1,-9,5900866271632136,2,-7,15669934071015842,3,-5,12484154708176408]⟩
def localLedger : Ledger := fun key => if key = (527,2632,7,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12484154708176408),(-16318180760227671,-13598483966856393),(15069044353181679,15669934071015842),(-2719696793371279,-1359848396685640),(4305441243766194,5900866271632136)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2632S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12918559768513574),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,8,5,2,0,3,1,1,9,1,0,0] [0],.land 527 2635 0 0],[0,1,-9,278382264774548]⟩
def localLedger : Ledger := fun key => if key = (527,2635,0,0) then some [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12918559768513574),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(278382264774548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2635S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0035 : List (Ledger × CropRoute.Packet × Box) := [(P527L2627S1O0.localLedger,P527L2627S1O0.packet,P527L2627S1O0.box),(P527L2631S0O0.localLedger,P527L2631S0O0.packet,P527L2631S0O0.box),(P527L2631S1O0.localLedger,P527L2631S1O0.packet,P527L2631S1O0.box),(P527L2631S2O0.localLedger,P527L2631S2O0.packet,P527L2631S2O0.box),(P527L2631S3O0.localLedger,P527L2631S3O0.packet,P527L2631S3O0.box),(P527L2631S4O0.localLedger,P527L2631S4O0.packet,P527L2631S4O0.box),(P527L2631S5O0.localLedger,P527L2631S5O0.packet,P527L2631S5O0.box),(P527L2631S9O0.localLedger,P527L2631S9O0.packet,P527L2631S9O0.box),(P527L2631S13O0.localLedger,P527L2631S13O0.packet,P527L2631S13O0.box),(P527L2632S0O0.localLedger,P527L2632S0O0.packet,P527L2632S0O0.box),(P527L2632S3O0.localLedger,P527L2632S3O0.packet,P527L2632S3O0.box),(P527L2632S4O0.localLedger,P527L2632S4O0.packet,P527L2632S4O0.box),(P527L2632S5O0.localLedger,P527L2632S5O0.packet,P527L2632S5O0.box),(P527L2632S6O0.localLedger,P527L2632S6O0.packet,P527L2632S6O0.box),(P527L2632S7O0.localLedger,P527L2632S7O0.packet,P527L2632S7O0.box),(P527L2635S0O0.localLedger,P527L2635S0O0.packet,P527L2635S0O0.box)]
private theorem batchOK_Part0527Block0035 : CropRoute.batchPackets batchRows_Part0527Block0035 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2627S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S9O0
namespace FifthStrict.CloudRoute.Crop.P527L2631S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2631S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2632S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2632S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2632S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2632S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2632S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2632S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2632S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2635S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0035 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0035 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2635S0O0
