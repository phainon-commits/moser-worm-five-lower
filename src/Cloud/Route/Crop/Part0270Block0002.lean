import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L865S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,11,4,0,2,0,3,1,1,8,1,0,0] [0],.land 270 865 5 0],[0,1,-7,215865816763182]⟩
def localLedger : Ledger := fun key => if key = (270,865,5,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(215865816763182,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L865S5O0
namespace FifthStrict.CloudRoute.Crop.P270L865S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,11,4,0,2,0,3,1,1,8,1,0,0] [0],.land 270 865 6 0],[0,1,-7,512880013628117]⟩
def localLedger : Ledger := fun key => if key = (270,865,6,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-13598483966856393,-10878787173485114),(512880013628117,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L865S6O0
namespace FifthStrict.CloudRoute.Crop.P270L865S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 865 7 0,.corner [1,72057594037927936,7,2,3,1,11,6,4,7,2,0,3,1,1,3,1,0,0] [0]],[0,1,-7,8393172716937776]⟩
def localLedger : Ledger := fun key => if key = (270,865,7,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-13598483966856393),(4305441243766194,8393172716937776),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L865S7O0
namespace FifthStrict.CloudRoute.Crop.P270L911S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,8,5,1,11,4,12,2,0,4,1,1,2,1,0,0] [0],.land 270 911 0 0,.corner [1,72057594037927936,5,9,2,5,1,4,0] [0]],[0,1,-7,80012752419715,2,-5,3495415167876053]⟩
def localLedger : Ledger := fun key => if key = (270,911,0,0) then some [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,3495415167876053),(-21757574346970227,-16318180760227671),(80012752419715,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S0O0
namespace FifthStrict.CloudRoute.Crop.P270L911S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,2,5,1,11,4,0] [0],.land 270 911 3 0,.corner [1,72057594037927936,4,2,5,1,4,0] [0]],[0,1,-7,143346333547471,2,-5,3438490389162030]⟩
def localLedger : Ledger := fun key => if key = (270,911,3,0) then some [(9432317002704587,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,3438490389162030),(-16318180760227671,-10878787173485114),(143346333547471,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S3O0
namespace FifthStrict.CloudRoute.Crop.P270L911S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 911 7 0,.corner [1,72057594037927936,5,2,8,1,4,9,0] [6,0,9,0,8,0,0]],[0,1,-5,4208608807746146]⟩
def localLedger : Ledger := fun key => if key = (270,911,7,0) then some [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4208608807746146),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S7O0
namespace FifthStrict.CloudRoute.Crop.P270L911S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,64938994071666688,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0,1756154668787200,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0,5362445297474048,6,11,4,9,2,3,1,2,1,4,1,1,9,1,0,0] [4,0,0],.land 270 911 10 0],[0,1,-5,838098993951378]⟩
def localLedger : Ledger := fun key => if key = (270,911,10,0) then some [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(838098993951378,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S10O0
namespace FifthStrict.CloudRoute.Crop.P270L911S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,64938994071666688,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0,1756154668787200,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0,5362445297474048,6,11,4,9,2,3,1,2,1,4,1,1,9,1,0,0] [4,12,0,1,0,0,0],.land 270 911 11 0,.corner [1,72057594037927936,5,2,1,6,4,9,0] [0]],[0,1,2,-7,8352914859724726,-5,1594660496793198]⟩
def localLedger : Ledger := fun key => if key = (270,911,11,0) then some [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(1594660496793198,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8352914859724726),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S11O0
namespace FifthStrict.CloudRoute.Crop.P270L911S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,64938994071666688,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0,1756154668787200,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0,5362445297474048,6,11,4,9,2,3,1,2,1,4,1,1,9,1,0,0] [4,12,0,1,0,0,0],.land 270 911 19 0],[0,1,-5,521903786129487]⟩
def localLedger : Ledger := fun key => if key = (270,911,19,0) then some [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(521903786129487,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S19O0
namespace FifthStrict.CloudRoute.Crop.P270L911S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,64938994071666688,6,9,2,10,1,11,4,2,1,4,1,1,10,1,0,0,1756154668787200,6,11,4,0,2,10,1,2,0,3,1,1,4,1,0,0,5362445297474048,6,11,4,9,2,3,1,2,1,4,1,1,9,1,0,0] [4,12,0,1,0,0,0],.land 270 911 20 0,.corner [1,72057594037927936,6,2,10,1,11,6,4,2,0,3,1,1,10,1,0,0] [0]],[0,1,2,-7,6953981523312989,-5,2309191525608636]⟩
def localLedger : Ledger := fun key => if key = (270,911,20,0) then some [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(-27196967933712784,-21757574346970227),(2309191525608636,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6953981523312989),(-5439393586742557,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L911S20O0
namespace FifthStrict.CloudRoute.Crop.P270L911S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,47451167351582976,5,2,1,11,6,4,0,24606426686344960,5,2,10,1,6,4,0] [1,0,0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L911S21O0
namespace FifthStrict.CloudRoute.Crop.P270L1198S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,11,4,9,2,0,3,1,1,8,1,0,0] [0],.land 270 1198 2 0,.corner [1,72057594037927936,7,2,8,5,1,11,4,9,2,1,4,1,1,5,1,0,0] [0]],[0,1,-7,1515372643769505,2,-5,6651637226217069]⟩
def localLedger : Ledger := fun key => if key = (270,1198,2,0) then some [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,6651637226217069),(-21757574346970227,-16318180760227671),(1515372643769505,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L1198S2O0
namespace FifthStrict.CloudRoute.Crop.P270L1198S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,1,11,4,7,9,2,1,4,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,2,8,1,11,4,7,9,2,0,3,1,1,8,1,0,0] [0],.land 270 1198 3 0,.corner [1,72057594037927936,5,2,8,1,4,7,0] [0]],[0,1,2,-7,3037482672581556,-6,-21650710052708218,3,-5,5063600263467836]⟩
def localLedger : Ledger := fun key => if key = (270,1198,3,0) then some [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,5063600263467836),(-21650710052708218,-16318180760227671),(3037482672581556,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L1198S3O0
namespace FifthStrict.CloudRoute.Crop.P270L1198S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,8,5,1,11,4,9,1,2,0] [0],.land 270 1198 5 0,.corner [1,72057594037927936,7,2,8,5,1,11,4,9,2,1,4,1,1,5,1,0,0] [0]],[0,1,-7,2137188607488221,2,-5,5685146731784851]⟩
def localLedger : Ledger := fun key => if key = (270,1198,5,0) then some [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(4305441243766194,5685146731784851),(-16318180760227671,-10878787173485114),(2137188607488221,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L1198S5O0
namespace FifthStrict.CloudRoute.Crop.P270L1441S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,8,5,1,11,4,12,2,0,4,1,1,2,1,0,0] [0],.land 270 1441 0 0],[0,1,-7,5141925427035182]⟩
def localLedger : Ledger := fun key => if key = (270,1441,0,0) then some [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(5141925427035182,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L1441S0O0
namespace FifthStrict.CloudRoute.Crop.P270L1441S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,8,5,1,11,4,7,2,0,4,1,1,2,1,0,0] [0],.land 270 1441 1 0],[0,1,-7,5151676260660394]⟩
def localLedger : Ledger := fun key => if key = (270,1441,1,0) then some [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(5151676260660394,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P270L1441S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P270L865S5O0.localLedger,P270L865S5O0.packet,P270L865S5O0.box),(P270L865S6O0.localLedger,P270L865S6O0.packet,P270L865S6O0.box),(P270L865S7O0.localLedger,P270L865S7O0.packet,P270L865S7O0.box),(P270L911S0O0.localLedger,P270L911S0O0.packet,P270L911S0O0.box),(P270L911S3O0.localLedger,P270L911S3O0.packet,P270L911S3O0.box),(P270L911S7O0.localLedger,P270L911S7O0.packet,P270L911S7O0.box),(P270L911S10O0.localLedger,P270L911S10O0.packet,P270L911S10O0.box),(P270L911S11O0.localLedger,P270L911S11O0.packet,P270L911S11O0.box),(P270L911S19O0.localLedger,P270L911S19O0.packet,P270L911S19O0.box),(P270L911S20O0.localLedger,P270L911S20O0.packet,P270L911S20O0.box),(P270L911S21O0.localLedger,P270L911S21O0.packet,P270L911S21O0.box),(P270L1198S2O0.localLedger,P270L1198S2O0.packet,P270L1198S2O0.box),(P270L1198S3O0.localLedger,P270L1198S3O0.packet,P270L1198S3O0.box),(P270L1198S5O0.localLedger,P270L1198S5O0.packet,P270L1198S5O0.box),(P270L1441S0O0.localLedger,P270L1441S0O0.packet,P270L1441S0O0.box),(P270L1441S1O0.localLedger,P270L1441S1O0.packet,P270L1441S1O0.box)]
private theorem batchOK_Part0270Block0002 : CropRoute.batchPackets batchRows_Part0270Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L865S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L865S5O0
namespace FifthStrict.CloudRoute.Crop.P270L865S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L865S6O0
namespace FifthStrict.CloudRoute.Crop.P270L865S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L865S7O0
namespace FifthStrict.CloudRoute.Crop.P270L911S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S0O0
namespace FifthStrict.CloudRoute.Crop.P270L911S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S3O0
namespace FifthStrict.CloudRoute.Crop.P270L911S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S7O0
namespace FifthStrict.CloudRoute.Crop.P270L911S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S10O0
namespace FifthStrict.CloudRoute.Crop.P270L911S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S11O0
namespace FifthStrict.CloudRoute.Crop.P270L911S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S19O0
namespace FifthStrict.CloudRoute.Crop.P270L911S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S20O0
namespace FifthStrict.CloudRoute.Crop.P270L911S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L911S21O0
namespace FifthStrict.CloudRoute.Crop.P270L1198S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L1198S2O0
namespace FifthStrict.CloudRoute.Crop.P270L1198S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L1198S3O0
namespace FifthStrict.CloudRoute.Crop.P270L1198S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L1198S5O0
namespace FifthStrict.CloudRoute.Crop.P270L1441S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L1441S0O0
namespace FifthStrict.CloudRoute.Crop.P270L1441S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L1441S1O0
