import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2613S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,25425515057281024,5,2,1,11,5,9,0,24952150631744768,5,2,7,1,8,4,0,21473037564788992,5,2,7,1,4,5,0,206890784113152,4,2,1,11,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2613S26O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2613 27 0,.corner [1,72057594037927936,8,2,7,1,11,4,5,12,9,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,5,2,7,1,11,5,0] [0],.corner [1,72057594037927936,5,0,7,1,11,5,0] [0]],[0,1,-9,5912562660296372,2,-7,14738939867982648,3,-5,11571705247544815]⟩
def localLedger : Ledger := fun key => if key = (527,2613,27,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11571705247544815),(-14958332363542032,-13598483966856393),(12916323731298582,14738939867982648),(-5439393586742557,-2719696793371279),(4305441243766194,5912562660296372)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S27O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [4,14823987284129792,6,1,8,4,5,2,7,2,1,4,1,1,4,1,0,0,38680872260393984,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1080291693252608,5,2,7,1,8,4,0,17472442800151552,5,2,7,1,4,5,0] [0],.corner [1,72057594037927936,5,2,1,11,5,9,0] [0],.corner [1,72057594037927936,5,2,1,11,5,0,0] [0],.land 527 2613 28 0,.corner [1,72057594037927936,7,2,7,1,11,4,5,9,2,2,6,1,1,11,1,0,0] [0],.corner [1,72057594037927936,6,2,7,1,11,4,5,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,2,1,11,4,5,0] [0]],[0,1,2,-3,8842797190035550,-1,7074237752028440,3,4,-9,5038571778754702,5,-8,-4065020360682707,0,1,2,-3,8842797190035550,-1,7074237752028440,-7,15072265327635175,-6,-14985242812467451,6,-5,11820141817389081]⟩
def localLedger : Ledger := fun key => if key = (527,2613,28,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11820141817389081),(-14985242812467451,-14958332363542032),(15069044353181679,15072265327635175),(-5439393586742557,-4065020360682707),(4305441243766194,5038571778754702)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S28O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2613 29 0,.corner [1,72057594037927936,5,2,7,1,11,5,0] [0],.corner [4,14823987284129792,6,1,8,4,5,2,7,2,1,4,1,1,4,1,0,0,38680872260393984,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1080291693252608,5,2,7,1,8,4,0,17472442800151552,5,2,7,1,4,5,0] [0],.corner [1,72057594037927936,5,2,1,11,8,5,0] [0],.corner [1,72057594037927936,5,2,0,1,11,4,0] [0]],[0,1,-9,6077692004521509,2,3,-1,7074237752028440,-7,16041585523785263,4,-5,12874351623923371]⟩
def localLedger : Ledger := fun key => if key = (527,2613,29,0) then some [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12874351623923371),(-14958332363542032,-13598483966856393),(15069044353181679,16041585523785263),(-5439393586742557,-2719696793371279),(4305441243766194,6077692004521509)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2613S29O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [3,26930402033666304,4,2,1,11,5,0,27020756623449344,5,2,7,1,8,4,0,18106435380812288,5,2,7,1,4,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2613S30O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [4,6043671382150656,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0,43546688767270400,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1020262284825088,6,2,7,1,8,4,5,2,0,3,1,1,7,1,0,0,21446971603681792,5,2,7,1,4,5,0] [0],.corner [4,6043671382150656,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0,43546688767270400,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1020262284825088,6,2,7,1,8,4,5,2,0,3,1,1,7,1,0,0,21446971603681792,5,2,7,1,4,5,0] [8,5,0,0,0],.corner [4,6043671382150656,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0,43546688767270400,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1020262284825088,6,2,7,1,8,4,5,2,0,3,1,1,7,1,0,0,21446971603681792,5,2,7,1,4,5,0] [8,0,0],.land 527 2624 2 0,.corner [1,72057594037927936,7,0,9,10,1,4,5,2,2,2,5,1,1,1,1,0,0] [0]],[0,1,2,3,-9,1113453398624452,-7,14137267604677233,-6,-15314051702125681,4,-5,11711012752946461]⟩
def localLedger : Ledger := fun key => if key = (527,2624,2,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11711012752946461),(-15314051702125681,-13598483966856393),(14137267604677233,15069044353181679),(-5439393586742557,-2719696793371279),(1113453398624452,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,7,10,1,11,4,5,2,2,2,6,1,1,10,1,0,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 527 2624 12 0,.corner [1,72057594037927936,8,0,9,10,1,11,4,5,2,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-9,398996589130874,-7,13597868234715337,3,-5,12528432658560834]⟩
def localLedger : Ledger := fun key => if key = (527,2624,12,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12528432658560834),(-16318180760227671,-13598483966856393),(13597868234715337,15069044353181679),(-5439393586742557,-2719696793371279),(398996589130874,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2624 18 0,.corner [1,72057594037927936,7,0,2,9,1,11,8,5,2,3,6,1,1,11,1,0,0] [0]],[0,1,-7,16699915232130819]⟩
def localLedger : Ledger := fun key => if key = (527,2624,18,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16699915232130819),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S18O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2624 19 0,.corner [1,72057594037927936,5,0,1,11,4,5,0] [0],.corner [1,72057594037927936,5,0,9,1,11,5,0] [0]],[0,1,-9,4189608661350226,2,-7,16655677633999054]⟩
def localLedger : Ledger := fun key => if key = (527,2624,19,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16655677633999054),(-2719696793371279,0),(2152720621883097,4189608661350226)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S19O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [4,6043671382150656,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0,43546688767270400,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1020262284825088,6,2,7,1,8,4,5,2,0,3,1,1,7,1,0,0,21446971603681792,5,2,7,1,4,5,0] [8,0,0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [2,0,6,10,0,0,0],.corner [1,72057594037927936,5,0,2,1,11,5,0] [0]],[0,1,-1,2358079250676146,2,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P527L2624S27O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2624 28 0,.corner [1,72057594037927936,5,0,1,11,8,5,0] [0]],[0,1,-7,17207209341069116]⟩
def localLedger : Ledger := fun key => if key = (527,2624,28,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17207209341069116),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S28O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2624 29 0,.corner [1,72057594037927936,4,0,1,11,5,0] [0]],[0,1,-7,16185056516970420]⟩
def localLedger : Ledger := fun key => if key = (527,2624,29,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16185056516970420),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S29O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [4,6043671382150656,6,0,7,1,8,4,5,2,0,3,1,1,7,1,0,0,43546688767270400,6,8,5,0,2,7,1,2,1,4,1,1,0,1,0,0,1020262284825088,6,2,7,1,8,4,5,2,0,3,1,1,7,1,0,0,21446971603681792,5,2,7,1,4,5,0] [0],.land 527 2624 30 0,.corner [1,72057594037927936,7,0,7,1,11,4,5,2,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,4,0,1,11,5,0] [0],.corner [1,72057594037927936,6,0,1,11,4,5,2,2,2,5,1,1,4,1,0,0] [0]],[0,1,2,-9,5708349997641004,2,-8,-2927847043252849,3,-7,16169982068297685,-6,-16080009515230048,4,-5,12435560507909110]⟩
def localLedger : Ledger := fun key => if key = (527,2624,30,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12435560507909110),(-16080009515230048,-13598483966856393),(15069044353181679,16169982068297685),(-5439393586742557,-2927847043252849),(4305441243766194,5708349997641004)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2624S30O0
namespace FifthStrict.CloudRoute.Crop.P527L2626S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [4,39150657294498816,6,7,1,8,5,0,2,2,0,3,1,1,1,1,0,0,13685458474063616,6,7,1,8,4,5,2,2,2,5,1,1,4,1,0,0,12748057300068608,5,0,7,1,4,5,0,6473420969296896,5,2,7,1,4,5,0] [8,1,0,4,0,0,0],.corner [4,39150657294498816,6,7,1,8,5,0,2,2,0,3,1,1,1,1,0,0,13685458474063616,6,7,1,8,4,5,2,2,2,5,1,1,4,1,0,0,12748057300068608,5,0,7,1,4,5,0,6473420969296896,5,2,7,1,4,5,0] [0],.land 527 2626 0 0],[0,1,2,-9,741197382641053,-7,11905063853690599,1,-5,10753977656003900]⟩
def localLedger : Ledger := fun key => if key = (527,2626,0,0) then some [(0,4716158501352293),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10753977656003900),(-13598483966856393,-12238635570170754),(11905063853690599,12916323731298582),(-5439393586742557,-2719696793371279),(741197382641053,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2626S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2626S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,2,2,4,1,1,10,1,0,2,0,2,1,1,4,1,0,0] [0],.land 527 2626 3 0],[0,1,-7,10918328778213426]⟩
def localLedger : Ledger := fun key => if key = (527,2626,3,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10918328778213426,12916323731298582),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2626S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2626S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,1,11,4,5,1,3,0] [0],.land 527 2626 10 0,.corner [4,39150657294498816,6,7,1,8,5,0,2,2,0,3,1,1,1,1,0,0,13685458474063616,6,7,1,8,4,5,2,2,2,5,1,1,4,1,0,0,12748057300068608,5,0,7,1,4,5,0,6473420969296896,5,2,7,1,4,5,0] [8,5,0,0,0]],[0,1,-7,11038494904334836,2,-5,10092112802094843]⟩
def localLedger : Ledger := fun key => if key = (527,2626,10,0) then some [(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10092112802094843),(-13598483966856393,-10878787173485114),(11038494904334836,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2626S10O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0034 : List (Ledger × CropRoute.Packet × Box) := [(P527L2613S26O0.localLedger,P527L2613S26O0.packet,P527L2613S26O0.box),(P527L2613S27O0.localLedger,P527L2613S27O0.packet,P527L2613S27O0.box),(P527L2613S28O0.localLedger,P527L2613S28O0.packet,P527L2613S28O0.box),(P527L2613S29O0.localLedger,P527L2613S29O0.packet,P527L2613S29O0.box),(P527L2613S30O0.localLedger,P527L2613S30O0.packet,P527L2613S30O0.box),(P527L2624S2O0.localLedger,P527L2624S2O0.packet,P527L2624S2O0.box),(P527L2624S12O0.localLedger,P527L2624S12O0.packet,P527L2624S12O0.box),(P527L2624S18O0.localLedger,P527L2624S18O0.packet,P527L2624S18O0.box),(P527L2624S19O0.localLedger,P527L2624S19O0.packet,P527L2624S19O0.box),(P527L2624S27O0.localLedger,P527L2624S27O0.packet,P527L2624S27O0.box),(P527L2624S28O0.localLedger,P527L2624S28O0.packet,P527L2624S28O0.box),(P527L2624S29O0.localLedger,P527L2624S29O0.packet,P527L2624S29O0.box),(P527L2624S30O0.localLedger,P527L2624S30O0.packet,P527L2624S30O0.box),(P527L2626S0O0.localLedger,P527L2626S0O0.packet,P527L2626S0O0.box),(P527L2626S3O0.localLedger,P527L2626S3O0.packet,P527L2626S3O0.box),(P527L2626S10O0.localLedger,P527L2626S10O0.packet,P527L2626S10O0.box)]
private theorem batchOK_Part0527Block0034 : CropRoute.batchPackets batchRows_Part0527Block0034 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2613S26O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S26O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S27O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S28O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S29O0
namespace FifthStrict.CloudRoute.Crop.P527L2613S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2613S30O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S18O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S19O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S27O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S27O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S28O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S29O0
namespace FifthStrict.CloudRoute.Crop.P527L2624S30O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2624S30O0
namespace FifthStrict.CloudRoute.Crop.P527L2626S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2626S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2626S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2626S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2626S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0034 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0034 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2626S10O0
