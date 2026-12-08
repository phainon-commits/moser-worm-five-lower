import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P783L1857S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,0,6,1,11,4,0] [0],.land 783 1857 9 0,.corner [1,72057594037927936,5,2,0,1,11,8,0] [10,12,6,0,0,0,0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,0,-9,5604985540721417,0,-8,-517876487198707,2,-7,15683485222150615,-7,13359172410433118,3,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,9,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-16318180760227671,-13598483966856393),(13359172410433118,15683485222150615),(-2719696793371279,-517876487198707),(4305441243766194,5604985540721417)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S9O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,0,6,1,11,4,0] [0],.land 783 1857 10 0,.corner [1,72057594037927936,7,2,0,6,1,11,8,4,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,2,0,1,11,7,8,4,2,0,3,1,1,0,1,0,0] [0],.corner [1,72057594037927936,6,2,0,6,1,8,4,2,1,4,1,1,6,1,0,0] [0],.corner [1,72057594037927936,4,2,0,1,4,0] [0]],[0,1,2,-9,5604985540721417,2,-8,-517876487198707,3,-7,15584670481718583,-7,13291597519320290,4,-6,-11311619126472436,5,-5,13012871539822182]⟩
def localLedger : Ledger := fun key => if key = (783,1857,10,0) then some [(0,2358079250676146),(431528502873734856,438602740625763297),(0,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13012871539822182),(-13598483966856393,-11311619126472436),(13291597519320290,15584670481718583),(-2719696793371279,-517876487198707),(4305441243766194,5604985540721417)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1857S10O0
namespace FifthStrict.CloudRoute.Crop.P783L1862S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(3537118876014219,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(12916323731298582,13185413809033969),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1862 0 0,.corner [1,72057594037927936,5,2,0,1,7,8,0] [0]],[0,1,-7,15611739637494871]⟩
def localLedger : Ledger := fun key => if key = (783,1862,0,0) then some [(3537118876014219,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(12916323731298582,13185413809033969),(-14958332363542032,-13598483966856393),(15069044353181679,15611739637494871),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1862S0O0
namespace FifthStrict.CloudRoute.Crop.P783L1862S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(3537118876014219,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(12916323731298582,13454503886769356),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1862 1 0,.corner [1,72057594037927936,6,2,0,10,1,7,8,1,4,0] [0],.corner [1,72057594037927936,7,2,0,10,1,7,8,4,2,0,4,1,1,0,1,0,0] [0],.corner [2,33284424152327680,5,2,0,10,1,4,0,38773169885600256,5,2,0,1,11,4,0] [0]],[0,1,-7,15951746997842536,2,-6,-14310577647553496,3,-5,13329370830690913]⟩
def localLedger : Ledger := fun key => if key = (783,1862,1,0) then some [(3537118876014219,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(12916323731298582,13329370830690913),(-16318180760227671,-14310577647553496),(15069044353181679,15951746997842536),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1862S1O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16998104958570491),(12916323731298582,13185413809033969),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,1,4,8,0] [0],.corner [1,72057594037927936,5,0,6,10,1,4,0] [0],.land 783 1870 0 0],[0,1,2,-7,13437053699221191,-6,-15882207096140293]⟩
def localLedger : Ledger := fun key => if key = (783,1870,0,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16998104958570491),(12916323731298582,13185413809033969),(-15882207096140293,-13598483966856393),(13437053699221191,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S0O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,10,1,4,8,1,4,0] [0],.corner [1,72057594037927936,6,0,6,10,1,4,8,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 783 1870 2 0],[0,1,2,3,-9,1604009249043679,-7,12943134920888214,-6,-16084991577281830]⟩
def localLedger : Ledger := fun key => if key = (783,1870,2,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16084991577281830,-13598483966856393),(12943134920888214,15069044353181679),(-2719696793371279,0),(1604009249043679,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S2O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 783 1870 4 0],[0,1,-9,1435135792232332]⟩
def localLedger : Ledger := fun key => if key = (783,1870,4,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1435135792232332,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1870 5 0,.corner [1,72057594037927936,5,0,10,1,7,8,0] [0]],[0,1,-7,17078436655915816]⟩
def localLedger : Ledger := fun key => if key = (783,1870,5,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078436655915816),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S5O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 783 1870 6 0],[0,1,-9,1464720478616484]⟩
def localLedger : Ledger := fun key => if key = (783,1870,6,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(1464720478616484,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S6O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1870 7 0,.corner [1,72057594037927936,5,0,10,1,7,8,0] [0]],[0,1,-7,17078399906542856]⟩
def localLedger : Ledger := fun key => if key = (783,1870,7,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078399906542856),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S7O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,1,4,8,0] [0],.corner [1,72057594037927936,5,0,9,6,1,4,0] [0],.corner [1,72057594037927936,6,0,9,10,1,4,8,2,0,3,1,1,9,1,0,0] [0],.land 783 1870 8 0],[0,1,2,3,-9,229421291353597,-7,12943109700730301,-6,-16085021120895385]⟩
def localLedger : Ledger := fun key => if key = (783,1870,8,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16085021120895385,-13598483966856393),(12943109700730301,15069044353181679),(-5439393586742557,-2719696793371279),(229421291353597,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S8O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,1,11,4,8,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,9,6,1,11,4,8,2,2,4,1,1,1,1,0,2,0,2,1,1,4,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,11,4,8,2,0,3,1,1,9,1,0,0] [0],.land 783 1870 10 0,.corner [1,72057594037927936,5,0,6,1,11,4,0] [0]],[0,1,2,3,4,-9,3455206309826949,-9,245689013783599,-7,12943134920888214,-6,-16084991577281830]⟩
def localLedger : Ledger := fun key => if key = (783,1870,10,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-16084991577281830,-13598483966856393),(12943134920888214,15069044353181679),(-2719696793371279,0),(245689013783599,3455206309826949)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S10O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,10,1,4,0] [0],.land 783 1870 11 0],[0,1,-9,54444556327237]⟩
def localLedger : Ledger := fun key => if key = (783,1870,11,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(54444556327237,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S11O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1870 12 0,.corner [1,72057594037927936,5,0,9,1,11,8,0] [0]],[0,1,-7,17078430891308292]⟩
def localLedger : Ledger := fun key => if key = (783,1870,12,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078430891308292),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S12O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,11,4,0] [0],.land 783 1870 13 0,.corner [1,72057594037927936,6,0,9,6,1,11,4,1,5,0] [0]],[0,1,2,-9,3457097821670444,-9,68622608530139]⟩
def localLedger : Ledger := fun key => if key = (783,1870,13,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(68622608530139,3457097821670444)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S13O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 783 1870 14 0,.corner [1,72057594037927936,5,0,1,11,8,4,0] [0],.corner [1,72057594037927936,6,0,9,1,11,7,8,2,1,5,1,1,1,1,0,0] [0]],[0,1,-9,4055131176476943,2,-7,17078399906542856]⟩
def localLedger : Ledger := fun key => if key = (783,1870,14,0) then some [(2358079250676146,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17078399906542856),(-2719696793371279,0),(0,4055131176476943)] else (none)
end FifthStrict.CloudRoute.Crop.P783L1870S14O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0783Block0018 : List (Ledger × CropRoute.Packet × Box) := [(P783L1857S9O0.localLedger,P783L1857S9O0.packet,P783L1857S9O0.box),(P783L1857S10O0.localLedger,P783L1857S10O0.packet,P783L1857S10O0.box),(P783L1862S0O0.localLedger,P783L1862S0O0.packet,P783L1862S0O0.box),(P783L1862S1O0.localLedger,P783L1862S1O0.packet,P783L1862S1O0.box),(P783L1870S0O0.localLedger,P783L1870S0O0.packet,P783L1870S0O0.box),(P783L1870S2O0.localLedger,P783L1870S2O0.packet,P783L1870S2O0.box),(P783L1870S4O0.localLedger,P783L1870S4O0.packet,P783L1870S4O0.box),(P783L1870S5O0.localLedger,P783L1870S5O0.packet,P783L1870S5O0.box),(P783L1870S6O0.localLedger,P783L1870S6O0.packet,P783L1870S6O0.box),(P783L1870S7O0.localLedger,P783L1870S7O0.packet,P783L1870S7O0.box),(P783L1870S8O0.localLedger,P783L1870S8O0.packet,P783L1870S8O0.box),(P783L1870S10O0.localLedger,P783L1870S10O0.packet,P783L1870S10O0.box),(P783L1870S11O0.localLedger,P783L1870S11O0.packet,P783L1870S11O0.box),(P783L1870S12O0.localLedger,P783L1870S12O0.packet,P783L1870S12O0.box),(P783L1870S13O0.localLedger,P783L1870S13O0.packet,P783L1870S13O0.box),(P783L1870S14O0.localLedger,P783L1870S14O0.packet,P783L1870S14O0.box)]
private theorem batchOK_Part0783Block0018 : CropRoute.batchPackets batchRows_Part0783Block0018 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P783L1857S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S9O0
namespace FifthStrict.CloudRoute.Crop.P783L1857S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1857S10O0
namespace FifthStrict.CloudRoute.Crop.P783L1862S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1862S0O0
namespace FifthStrict.CloudRoute.Crop.P783L1862S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1862S1O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S0O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S2O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S4O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S5O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S6O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S7O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S8O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S10O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S11O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S12O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S13O0
namespace FifthStrict.CloudRoute.Crop.P783L1870S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0783Block0018 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0783Block0018 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P783L1870S14O0
