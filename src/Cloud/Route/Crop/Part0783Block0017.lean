import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L1851S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,4,8,0] [0],.land 783 1851 1 0],[0,1,-6,-16045470869255788,0,-5,12240258487332472]⟩
def localLedger : Ledger := fun key => if key = (783,1851,1,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12240258487332472),(-16045470869255788,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S1O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,11,4,8,0] [0],.land 783 1851 3 0,.corner [1,72057594037927936,4,0,1,4,8,0] [0]],[0,1,-6,-16045467266376086,2,-5,12240253443300889]⟩
def localLedger : Ledger := fun key => if key = (783,1851,3,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12240253443300889),(-16045467266376086,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S3O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1851 4 0,.corner [4,10685457944568320,5,0,2,1,4,8,0,21610424602861056,4,0,6,1,8,0,36817350592253440,5,0,6,1,7,8,0,2944360898245120,5,0,6,1,4,8,0] [0]],[0,1,-7,16120572896641818]⟩
def localLedger : Ledger := fun key => if key = (783,1851,4,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16120572896641818),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,4,8,2,1,4,1,1,1,1,0,0] [0],.land 783 1851 5 0,.corner [1,72057594037927936,5,0,1,11,4,8,0] [0],.corner [4,10685457944568320,5,0,2,1,4,8,0,21610424602861056,4,0,6,1,8,0,36817350592253440,5,0,6,1,7,8,0,2944360898245120,5,0,6,1,4,8,0] [0]],[0,1,2,-9,3327941069540922,0,-8,-990481349791205,3,-7,16120572896641818,-6,-15393696240239863,0,-5,12044029806096506]⟩
def localLedger : Ledger := fun key => if key = (783,1851,5,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(10763603109415485,12044029806096506),(-15393696240239863,-13598483966856393),(15069044353181679,16120572896641818),(-2719696793371279,-990481349791205),(2152720621883097,3327941069540922)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S5O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,4,8,0] [0],.land 783 1851 7 0],[0,1,-6,-16045470869255788,0,-5,12240258487332472]⟩
def localLedger : Ledger := fun key => if key = (783,1851,7,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12240258487332472),(-16045470869255788,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S7O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 783 1851 8 0,.corner [4,10685457944568320,5,0,2,1,4,8,0,21610424602861056,4,0,6,1,8,0,36817350592253440,5,0,6,1,7,8,0,2944360898245120,5,0,6,1,4,8,0] [0]],[0,1,-7,16666871060656906]⟩
def localLedger : Ledger := fun key => if key = (783,1851,8,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16666871060656906),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S8O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,1,4,8,0] [0],.land 783 1851 9 0,.corner [1,72057594037927936,5,0,1,11,4,8,0] [0]],[0,1,2,-9,6143124623363590,-6,-16045444207945994,0,-5,12240224620263274]⟩
def localLedger : Ledger := fun key => if key = (783,1851,9,0) then some [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12240224620263274),(-16045444207945994,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6143124623363590)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1851S9O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(12916323731298582,13454503886769356),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,6,1,4,8,0] [0],.corner [1,72057594037927936,6,2,9,1,11,4,8,2,0,3,1,1,9,1,0,0] [0]],[0,1,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L1857S0O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,0,6,1,8,0] [0],.corner [1,72057594037927936,5,2,0,1,4,8,0] [0]],[0,1,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L1857S1O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,0,6,1,8,0] [0],.corner [1,72057594037927936,5,2,0,1,4,8,0] [0]],[0,1,-2,435065621749749076]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P783L1857S2O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,0,6,10,1,4,1,5,0] [0],.corner [1,72057594037927936,5,2,9,10,1,4,0] [0],.land 783 1857 3 0,.corner [1,72057594037927936,5,2,0,1,7,8,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,1071303308991966,3,-7,15683485222150615,-7,13359173131009058,4,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,3,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359173131009058,15683485222150615),(-5439393586742557,-2719696793371279),(1071303308991966,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S3O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,0,6,10,1,7,4,2,1,5,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,4,2,0,3,1,1,9,1,0,0] [0],.land 783 1857 4 0,.corner [1,72057594037927936,7,2,0,10,1,7,8,4,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,2,0,10,1,7,8,4,0] [0],.corner [1,72057594037927936,9,2,0,9,6,10,1,7,8,4,2,3,7,1,1,10,1,0,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,2,0,9,10,1,7,8,4,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,2,0,1,7,4,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,1071303308991966,3,-7,15584670481718583,-7,13291598239896230,4,5,6,-7,15069044353181679,-3,3537118876014220,7,-2,435065621749749076,-6,-11311619126472436,8,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,4,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291598239896230,15584670481718583),(-5439393586742557,-2719696793371279),(1071303308991966,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,0,6,10,1,11,4,2,2,6,1,1,10,1,0,0] [0],.corner [1,72057594037927936,8,2,0,9,10,1,7,8,4,2,0,4,1,1,0,1,0,0] [0],.land 783 1857 5 0,.corner [1,72057594037927936,7,2,0,10,1,7,8,4,2,0,4,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,2,0,10,1,7,8,4,0] [0],.corner [1,72057594037927936,5,2,0,10,11,4,0] [0],.corner [1,72057594037927936,5,2,0,1,7,4,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,990938194937406,3,-7,15584670481718583,-7,13291597519320290,4,5,-3,3537118876014220,6,-2,435065621749749076,-6,-11311619126472436,7,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,5,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291597519320290,15584670481718583),(-2719696793371279,0),(990938194937406,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S5O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,9,6,1,11,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,2,9,10,1,11,4,2,1,4,1,1,10,1,0,0] [0],.land 783 1857 6 0,.corner [1,72057594037927936,5,2,9,1,11,8,0] [12,6,9,10,0,0,0,0,0],.corner [1,72057594037927936,6,2,9,1,11,7,8,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,2061114523158619,3,4,-2,435065621749749076,-7,15683485222150615,-7,13359173131009058,5,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,6,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359173131009058,15683485222150615),(-5439393586742557,-2719696793371279),(2061114523158619,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S6O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,9,6,1,11,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,4,2,0,4,1,1,9,1,0,0] [0],.land 783 1857 7 0,.corner [1,72057594037927936,7,2,9,1,11,7,8,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,2,9,6,10,1,11,7,8,4,2,0,5,1,1,9,1,2,2,5,1,1,10,1,0,0,0] [0],.corner [1,72057594037927936,7,2,9,10,1,7,8,4,1,4,0] [0],.corner [1,72057594037927936,7,2,9,1,11,7,8,4,0] [0],.corner [1,72057594037927936,9,2,9,6,10,1,11,7,8,4,2,0,5,1,1,9,1,2,3,5,1,1,1,1,0,0,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,2061114523158619,3,-7,15584670481718583,-7,13291598239896230,4,5,-7,15069044353181679,6,-3,10611356628042660,7,5,-7,15069044353181679,6,-3,10611356628042660,-2,435065621749749076,-6,-11311619126472436,8,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,7,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291598239896230,15584670481718583),(-5439393586742557,-2719696793371279),(2061114523158619,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S7O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,0,6,1,11,4,0] [0],.land 783 1857 8 0,.corner [1,72057594037927936,8,2,0,6,1,11,4,12,9,1,4,0] [0],.corner [1,72057594037927936,5,2,0,1,7,8,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,7210188784098306,3,-7,15683485222150615,-7,13359172410433118,4,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,8,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359172410433118,15683485222150615),(-5439393586742557,-2719696793371279),(4305441243766194,7210188784098306)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0017 : List (Ledger × CropRoute.Packet × Box) := [(P783L1851S1O0.localLedger,P783L1851S1O0.packet,P783L1851S1O0.box),(P783L1851S3O0.localLedger,P783L1851S3O0.packet,P783L1851S3O0.box),(P783L1851S4O0.localLedger,P783L1851S4O0.packet,P783L1851S4O0.box),(P783L1851S5O0.localLedger,P783L1851S5O0.packet,P783L1851S5O0.box),(P783L1851S7O0.localLedger,P783L1851S7O0.packet,P783L1851S7O0.box),(P783L1851S8O0.localLedger,P783L1851S8O0.packet,P783L1851S8O0.box),(P783L1851S9O0.localLedger,P783L1851S9O0.packet,P783L1851S9O0.box),(P783L1857S0O0.localLedger,P783L1857S0O0.packet,P783L1857S0O0.box),(P783L1857S1O0.localLedger,P783L1857S1O0.packet,P783L1857S1O0.box),(P783L1857S2O0.localLedger,P783L1857S2O0.packet,P783L1857S2O0.box),(P783L1857S3O0.localLedger,P783L1857S3O0.packet,P783L1857S3O0.box),(P783L1857S4O0.localLedger,P783L1857S4O0.packet,P783L1857S4O0.box),(P783L1857S5O0.localLedger,P783L1857S5O0.packet,P783L1857S5O0.box),(P783L1857S6O0.localLedger,P783L1857S6O0.packet,P783L1857S6O0.box),(P783L1857S7O0.localLedger,P783L1857S7O0.packet,P783L1857S7O0.box),(P783L1857S8O0.localLedger,P783L1857S8O0.packet,P783L1857S8O0.box)]
private theorem batchOK_Part0783Block0017 : CropRoute.batchPackets batchRows_Part0783Block0017 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L1851S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S1O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S3O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S5O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S7O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S8O0
namespace FifthStrict.CloudRoute.Crop.P783L1851S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1851S9O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S0O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S1O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S2O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S3O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S5O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S6O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S7O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0017 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0017 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S8O0
