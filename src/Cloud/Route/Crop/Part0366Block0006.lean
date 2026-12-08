import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P366L6955S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 366 6955 3 0,.corner [1,72057594037927936,7,0,2,1,6,4,7,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,1,6,4,12,1,3,0] [0],.corner [1,72057594037927936,5,0,1,6,4,12,0] [0]],[0,1,-7,16143334449446519,2,-6,15630186381568581,3,-5,11204015521295600]⟩
def localLedger : Ledger := fun key => if key = (366,6955,3,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,11204015521295600),(10878787173485113,15630186381568581),(12916323731298582,16143334449446519),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P366L6955S3O0
namespace FifthStrict.CloudRoute.Crop.P366L7241S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,1,11,6,4,0] [0],.land 366 7241 2 0],[0,1,-7,9947893130507631]⟩
def localLedger : Ledger := fun key => if key = (366,7241,2,0) then some [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(9947893130507631,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P366L7241S2O0
namespace FifthStrict.CloudRoute.Crop.P366L7360S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4759469388399738,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,1,4,12,1,1,0] [0],.land 366 7360 0 0],[0,1,-7,4944908435720441]⟩
def localLedger : Ledger := fun key => if key = (366,7360,0,0) then some [(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4944908435720441,8610882487532388),(-4759469388399738,-4079545190056918),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P366L7360S0O0
namespace FifthStrict.CloudRoute.Crop.P366L7711S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,2719696793371278),(6458161865649291,8610882487532388),(-3059658892542689,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [4,44712402585754368,5,9,2,1,4,12,0,2570252439010304,6,4,0,9,2,5,1,0,22875423218555136,5,0,9,2,1,4,0,1899515794608128,8,8,1,6,4,7,12,0,9,2,1,5,1,1,6,1,0,0] [0],.land 366 7711 0 0,.corner [4,44712402585754368,5,9,2,1,4,12,0,2570252439010304,6,4,0,9,2,5,1,0,22875423218555136,5,0,9,2,1,4,0,1899515794608128,8,8,1,6,4,7,12,0,9,2,1,5,1,1,6,1,0,0] [4,0,0]],[0,1,-7,7332886293498267,2,-5,10701237261775659]⟩
def localLedger : Ledger := fun key => if key = (366,7711,0,0) then some [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10701237261775659),(0,2719696793371278),(7332886293498267,8610882487532388),(-3059658892542689,-2719696793371279),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P366L7711S0O0
namespace FifthStrict.CloudRoute.Crop.P366L7863S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 366 7863 1 0,.corner [1,72057594037927936,5,0,9,1,4,12,0] [0]],[0,1,-5,14121087792511958]⟩
def localLedger : Ledger := fun key => if key = (366,7863,1,0) then some [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(12916323731298582,14121087792511958),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L7863S1O0
namespace FifthStrict.CloudRoute.Crop.P366L7933S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,10,1,6,4,12,2,1,5,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,6,4,12,2,2,5,1,1,1,1,0,0] [0],.land 366 7933 0 0,.corner [1,72057594037927936,6,0,10,1,6,4,12,1,3,0] [0]],[0,1,2,-9,495734629702732,-7,8909903488391279,3,-6,5185973513694628]⟩
def localLedger : Ledger := fun key => if key = (366,7933,0,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,5185973513694628),(8909903488391279,12916323731298582),(-5439393586742557,-2719696793371279),(495734629702732,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L7933S0O0
namespace FifthStrict.CloudRoute.Crop.P366L7933S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(13454503886769356,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,10,1,6,4,12,2,0,4,1,1,5,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,6,4,12,2,2,5,1,1,1,1,0,0] [0],.land 366 7933 1 0,.corner [1,72057594037927936,6,0,10,1,6,4,12,1,3,0] [0]],[0,1,2,-9,1611678338777136,3,-7,12778787401558390,-7,10124174828562018,3,-6,2537669583056278]⟩
def localLedger : Ledger := fun key => if key = (366,7933,1,0) then some [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(13454503886769356,13992684042240130),(0,2537669583056278),(10124174828562018,12778787401558390),(-5439393586742557,-2719696793371279),(1611678338777136,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L7933S1O0
namespace FifthStrict.CloudRoute.Crop.P366L8425S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,11,4,0] [0],.land 366 8425 4 0],[0,1,-7,5289438130669926]⟩
def localLedger : Ledger := fun key => if key = (366,8425,4,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(5289438130669926,8610882487532388),(-1359848396685640,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8425S4O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,10,1,11,4,12,0,9,2,2,3,7,1,1,12,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,1,6,4,1,3,0] [0],.corner [1,72057594037927936,6,0,9,2,1,6,7,1,3,0] [0]],[0,0,1,2,-7,12916323731298582,0,-1,16506554754733027,-3,10611356628042660,-3,7074237752028440,0,0,1,2,-7,12916323731298582,0,-1,16506554754733027,-3,10611356628042660,-3,7074237752028440,-2,120262041784483484]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P366L8465S6O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 366 8465 8 0,.corner [1,72057594037927936,6,0,2,1,6,7,12,1,1,0] [0]],[0,1,-7,16991381714830774]⟩
def localLedger : Ledger := fun key => if key = (366,8465,8,0) then some [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,16991381714830774),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S8O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,5,1,4,0] [0],.land 366 8465 12 0],[0,1,-7,73077929569504]⟩
def localLedger : Ledger := fun key => if key = (366,8465,12,0) then some [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(73077929569504,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S12O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,1,1,0] [0],.land 366 8465 13 0],[0,1,-7,73078650145445]⟩
def localLedger : Ledger := fun key => if key = (366,8465,13,0) then some [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(73078650145445,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S13O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,1,1,0] [0],.land 366 8465 14 0],[0,1,-7,735071766571889]⟩
def localLedger : Ledger := fun key => if key = (366,8465,14,0) then some [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(735071766571889,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S14O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,1,1,0] [0],.land 366 8465 15 0,.corner [1,72057594037927936,5,0,8,5,1,4,0] [0]],[0,1,-7,1524720675444045,2,-5,15525003911551417]⟩
def localLedger : Ledger := fun key => if key = (366,8465,15,0) then some [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(8610882487532388,15525003911551417),(0,5439393586742556),(1524720675444045,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S15O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,1,1,0] [0],.land 366 8465 16 0,.corner [1,72057594037927936,6,0,8,5,1,3,4,2,1,4,1,1,5,1,0,0] [0]],[0,1,-7,1524722116595926,2,-5,15525150909043254]⟩
def localLedger : Ledger := fun key => if key = (366,8465,16,0) then some [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,15525150909043254),(0,5439393586742556),(1524722116595926,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S16O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,4,12,1,1,0] [0],.land 366 8465 17 0,.corner [1,72057594037927936,6,0,8,5,1,3,4,2,1,4,1,1,5,1,0,0] [0]],[0,1,-7,668351478524350,2,-5,15525150909043254]⟩
def localLedger : Ledger := fun key => if key = (366,8465,17,0) then some [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,15525150909043254),(5439393586742556,10878787173485113),(668351478524350,8610882487532388),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P366L8465S17O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0366Block0006 : List (Ledger × CropRoute.Packet × Box) := [(P366L6955S3O0.localLedger,P366L6955S3O0.packet,P366L6955S3O0.box),(P366L7241S2O0.localLedger,P366L7241S2O0.packet,P366L7241S2O0.box),(P366L7360S0O0.localLedger,P366L7360S0O0.packet,P366L7360S0O0.box),(P366L7711S0O0.localLedger,P366L7711S0O0.packet,P366L7711S0O0.box),(P366L7863S1O0.localLedger,P366L7863S1O0.packet,P366L7863S1O0.box),(P366L7933S0O0.localLedger,P366L7933S0O0.packet,P366L7933S0O0.box),(P366L7933S1O0.localLedger,P366L7933S1O0.packet,P366L7933S1O0.box),(P366L8425S4O0.localLedger,P366L8425S4O0.packet,P366L8425S4O0.box),(P366L8465S6O0.localLedger,P366L8465S6O0.packet,P366L8465S6O0.box),(P366L8465S8O0.localLedger,P366L8465S8O0.packet,P366L8465S8O0.box),(P366L8465S12O0.localLedger,P366L8465S12O0.packet,P366L8465S12O0.box),(P366L8465S13O0.localLedger,P366L8465S13O0.packet,P366L8465S13O0.box),(P366L8465S14O0.localLedger,P366L8465S14O0.packet,P366L8465S14O0.box),(P366L8465S15O0.localLedger,P366L8465S15O0.packet,P366L8465S15O0.box),(P366L8465S16O0.localLedger,P366L8465S16O0.packet,P366L8465S16O0.box),(P366L8465S17O0.localLedger,P366L8465S17O0.packet,P366L8465S17O0.box)]
private theorem batchOK_Part0366Block0006 : CropRoute.batchPackets batchRows_Part0366Block0006 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P366L6955S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L6955S3O0
namespace FifthStrict.CloudRoute.Crop.P366L7241S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L7241S2O0
namespace FifthStrict.CloudRoute.Crop.P366L7360S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L7360S0O0
namespace FifthStrict.CloudRoute.Crop.P366L7711S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L7711S0O0
namespace FifthStrict.CloudRoute.Crop.P366L7863S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L7863S1O0
namespace FifthStrict.CloudRoute.Crop.P366L7933S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L7933S0O0
namespace FifthStrict.CloudRoute.Crop.P366L7933S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L7933S1O0
namespace FifthStrict.CloudRoute.Crop.P366L8425S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8425S4O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S6O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S8O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S12O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S13O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S14O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S15O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S16O0
namespace FifthStrict.CloudRoute.Crop.P366L8465S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0366Block0006 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0366Block0006 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P366L8465S17O0
