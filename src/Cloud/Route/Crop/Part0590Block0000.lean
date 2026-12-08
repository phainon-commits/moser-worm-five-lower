import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P590L52S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,1,4,12,2,0,3,1,1,7,1,0,0] [0],.land 590 52 0 0],[0,1,-7,80149661848387]⟩
def localLedger : Ledger := fun key => if key = (590,52,0,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(80149661848387,4305441243766194),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L52S0O0
namespace FifthStrict.CloudRoute.Crop.P590L52S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,1,4,12,2,0,3,1,1,7,1,0,0] [0],.land 590 52 2 0],[0,1,-7,224546595116931]⟩
def localLedger : Ledger := fun key => if key = (590,52,2,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-10878787173485114,-8159090380113836),(224546595116931,4305441243766194),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L52S2O0
namespace FifthStrict.CloudRoute.Crop.P590L52S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,7,8,1,11,4,12,0] [0],.land 590 52 11 0],[0,1,-7,1821039516526514]⟩
def localLedger : Ledger := fun key => if key = (590,52,11,0) then some [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(1821039516526514,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L52S11O0
namespace FifthStrict.CloudRoute.Crop.P590L52S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 52 12 0,.corner [1,72057594037927936,7,9,2,1,11,5,6,12,0] [0]],[0,1,-7,7383330932780460]⟩
def localLedger : Ledger := fun key => if key = (590,52,12,0) then some [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,7383330932780460),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L52S12O0
namespace FifthStrict.CloudRoute.Crop.P590L63S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(12969435878718806,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,3,1,4,0] [0],.land 590 63 0 0,.corner [1,72057594037927936,9,0,9,2,3,1,11,5,6,12,2,2,6,1,1,3,1,0,2,2,5,1,1,0,1,0,0] [0]],[0,1,2,-7,8417778223573907,-7,4917952410366793]⟩
def localLedger : Ledger := fun key => if key = (590,63,0,0) then some [(12969435878718806,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4917952410366793,8417778223573907),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L63S0O0
namespace FifthStrict.CloudRoute.Crop.P590L63S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(12969435878718806,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,3,1,4,12,1,2,0] [0],.land 590 63 1 0,.corner [1,72057594037927936,8,0,7,2,3,1,4,5,12,2,0,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,1,5,6,12,1,1,0] [0]],[0,1,2,-9,3321406166337622,3,-7,8417779664725788,-7,4917947366335210]⟩
def localLedger : Ledger := fun key => if key = (590,63,1,0) then some [(12969435878718806,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(-5439393586742557,0),(4917947366335210,8417779664725788),(-5439393586742557,0),(0,3321406166337622)] else (none)
end FifthStrict.CloudRoute.Crop.P590L63S1O0
namespace FifthStrict.CloudRoute.Crop.P590L70S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 70 0 0,.corner [1,72057594037927936,6,0,2,1,11,5,12,0] [0],.corner [1,72057594037927936,7,0,2,10,1,5,6,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-9,3917317424999703,2,-7,8447569715252948]⟩
def localLedger : Ledger := fun key => if key = (590,70,0,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8447569715252948),(-2719696793371279,0),(0,3917317424999703)] else (none)
end FifthStrict.CloudRoute.Crop.P590L70S0O0
namespace FifthStrict.CloudRoute.Crop.P590L70S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 70 1 0,.corner [1,72057594037927936,7,0,7,1,5,4,12,9,2,1,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,1,5,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-9,2259304612104299,2,-7,6421499682378734]⟩
def localLedger : Ledger := fun key => if key = (590,70,1,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6421499682378734),(-5439393586742557,-2719696793371279),(0,2259304612104299)] else (none)
end FifthStrict.CloudRoute.Crop.P590L70S1O0
namespace FifthStrict.CloudRoute.Crop.P590L70S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 70 2 0,.corner [1,72057594037927936,7,0,2,3,1,11,5,12,0] [0],.corner [1,72057594037927936,6,0,2,10,1,5,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-9,3799708622890699,2,-7,7906500770837193]⟩
def localLedger : Ledger := fun key => if key = (590,70,2,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7906500770837193),(-2719696793371279,0),(0,3799708622890699)] else (none)
end FifthStrict.CloudRoute.Crop.P590L70S2O0
namespace FifthStrict.CloudRoute.Crop.P590L70S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 70 3 0,.corner [1,72057594037927936,8,0,2,3,1,5,4,12,9,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,0,2,3,1,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,2177704430887928,2,-7,5849517309544768]⟩
def localLedger : Ledger := fun key => if key = (590,70,3,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(6799241983428195,8159090380113834),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,5849517309544768),(-5439393586742557,-2719696793371279),(0,2177704430887928)] else (none)
end FifthStrict.CloudRoute.Crop.P590L70S3O0
namespace FifthStrict.CloudRoute.Crop.P590L70S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,5,12,0] [0],.corner [1,72057594037927936,6,9,2,1,5,6,12,0] [6,9,0,2,0,5,0,4,8,0,12,0,0,0,0],.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 590 70 5 0,.corner [1,72057594037927936,6,9,2,1,5,6,12,1,1,0] [0]],[0,1,2,-2,265283915701066510,3,-9,639752540026637,-8,-10839316905774898,4,-7,6972942038032189]⟩
def localLedger : Ledger := fun key => if key = (590,70,5,0) then some [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,6972942038032189),(-10839316905774898,-5439393586742557),(639752540026637,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L70S5O0
namespace FifthStrict.CloudRoute.Crop.P590L73S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 73 0 0,.corner [1,72057594037927936,8,0,9,2,3,1,11,5,6,2,2,6,1,1,3,1,0,0] [0]],[0,1,-7,8446546497417610]⟩
def localLedger : Ledger := fun key => if key = (590,73,0,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8446546497417610),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L73S0O0
namespace FifthStrict.CloudRoute.Crop.P590L73S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 73 1 0,.corner [1,72057594037927936,8,0,9,2,3,1,5,6,12,2,2,6,1,1,3,1,0,0] [0]],[0,1,-7,8446557306056715]⟩
def localLedger : Ledger := fun key => if key = (590,73,1,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8446557306056715),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L73S1O0
namespace FifthStrict.CloudRoute.Crop.P590L73S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 73 2 0,.corner [1,72057594037927936,8,0,9,2,3,1,11,5,6,2,2,6,1,1,3,1,0,0] [0]],[0,1,-7,7892734888072188]⟩
def localLedger : Ledger := fun key => if key = (590,73,2,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892734888072188),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L73S2O0
namespace FifthStrict.CloudRoute.Crop.P590L73S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 73 3 0,.corner [1,72057594037927936,8,0,9,2,3,1,5,6,12,2,2,6,1,1,3,1,0,0] [0]],[0,1,-7,7892743534983472]⟩
def localLedger : Ledger := fun key => if key = (590,73,3,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,7892743534983472),(-5439393586742557,-2719696793371279),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L73S3O0
namespace FifthStrict.CloudRoute.Crop.P590L73S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 590 73 4 0,.corner [1,72057594037927936,8,0,9,2,3,1,11,5,6,2,2,6,1,1,3,1,0,0] [0]],[0,1,-7,7129406456574265]⟩
def localLedger : Ledger := fun key => if key = (590,73,4,0) then some [(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,7129406456574265),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P590L73S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0590Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P590L52S0O0.localLedger,P590L52S0O0.packet,P590L52S0O0.box),(P590L52S2O0.localLedger,P590L52S2O0.packet,P590L52S2O0.box),(P590L52S11O0.localLedger,P590L52S11O0.packet,P590L52S11O0.box),(P590L52S12O0.localLedger,P590L52S12O0.packet,P590L52S12O0.box),(P590L63S0O0.localLedger,P590L63S0O0.packet,P590L63S0O0.box),(P590L63S1O0.localLedger,P590L63S1O0.packet,P590L63S1O0.box),(P590L70S0O0.localLedger,P590L70S0O0.packet,P590L70S0O0.box),(P590L70S1O0.localLedger,P590L70S1O0.packet,P590L70S1O0.box),(P590L70S2O0.localLedger,P590L70S2O0.packet,P590L70S2O0.box),(P590L70S3O0.localLedger,P590L70S3O0.packet,P590L70S3O0.box),(P590L70S5O0.localLedger,P590L70S5O0.packet,P590L70S5O0.box),(P590L73S0O0.localLedger,P590L73S0O0.packet,P590L73S0O0.box),(P590L73S1O0.localLedger,P590L73S1O0.packet,P590L73S1O0.box),(P590L73S2O0.localLedger,P590L73S2O0.packet,P590L73S2O0.box),(P590L73S3O0.localLedger,P590L73S3O0.packet,P590L73S3O0.box),(P590L73S4O0.localLedger,P590L73S4O0.packet,P590L73S4O0.box)]
private theorem batchOK_Part0590Block0000 : CropRoute.batchPackets batchRows_Part0590Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P590L52S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L52S0O0
namespace FifthStrict.CloudRoute.Crop.P590L52S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L52S2O0
namespace FifthStrict.CloudRoute.Crop.P590L52S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L52S11O0
namespace FifthStrict.CloudRoute.Crop.P590L52S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L52S12O0
namespace FifthStrict.CloudRoute.Crop.P590L63S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L63S0O0
namespace FifthStrict.CloudRoute.Crop.P590L63S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L63S1O0
namespace FifthStrict.CloudRoute.Crop.P590L70S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L70S0O0
namespace FifthStrict.CloudRoute.Crop.P590L70S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L70S1O0
namespace FifthStrict.CloudRoute.Crop.P590L70S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L70S2O0
namespace FifthStrict.CloudRoute.Crop.P590L70S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L70S3O0
namespace FifthStrict.CloudRoute.Crop.P590L70S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L70S5O0
namespace FifthStrict.CloudRoute.Crop.P590L73S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L73S0O0
namespace FifthStrict.CloudRoute.Crop.P590L73S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L73S1O0
namespace FifthStrict.CloudRoute.Crop.P590L73S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L73S2O0
namespace FifthStrict.CloudRoute.Crop.P590L73S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L73S3O0
namespace FifthStrict.CloudRoute.Crop.P590L73S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0590Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0590Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P590L73S4O0
