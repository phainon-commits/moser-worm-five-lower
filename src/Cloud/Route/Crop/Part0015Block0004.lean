import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P15L1106S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,5,1,7,0] [0],.corner [1,72057594037927936,9,0,2,5,3,10,1,6,7,12,2,0,5,1,1,2,1,2,1,5,1,1,5,1,0,0,0] [0],.corner [1,72057594037927936,8,0,2,3,10,1,6,7,12,1,5,0] [0],.corner [1,72057594037927936,8,0,2,5,3,10,1,6,7,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,2,3,10,1,6,7,0] [0]],[0,1,2,-7,10763603109415485,-2,82238013867330617,0,1,2,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,0,3,4,-7,10763603109415485,-2,82238013867330617,0,3,4,-7,10763603109415485,-2,82238013867330617,-1,2358079250676146,-3,3537118876014220]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P15L1106S16O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,3,1,7,0] [0],.land 15 1106 17 0,.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0]],[0,1,2,-7,12915206838590995,-5,900211919436131]⟩
def localLedger : Ledger := fun key => if key = (15,1106,17,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900211919436131,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12915206838590995),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S17O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,1,6,7,12,1,1,0] [0],.land 15 1106 18 0,.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0]],[0,1,2,-7,12916233659306036,-5,900214081163952]⟩
def localLedger : Ledger := fun key => if key = (15,1106,18,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(900214081163952,4305441243766194),(-2719696793371279,0),(8610882487532388,12916233659306036),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S18O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 20 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,0] [0]],[0,1,2,-7,17117363609366985,-5,4614267121445826]⟩
def localLedger : Ledger := fun key => if key = (15,1106,20,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4614267121445826,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17117363609366985),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S20O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 21 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,0] [0]],[0,1,2,-7,16153789285765482,-5,5189257898830876]⟩
def localLedger : Ledger := fun key => if key = (15,1106,21,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(5189257898830876,8610882487532388),(-2719696793371279,0),(12916323731298582,16153789285765482),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S21O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 22 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,1,3,0] [0]],[0,1,2,-7,17217881070746133,-5,4538735630799330]⟩
def localLedger : Ledger := fun key => if key = (15,1106,22,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4538735630799330,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17217881070746133),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S22O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,3,10,1,6,7,1,5,0] [0],.land 15 1106 23 0,.corner [1,72057594037927936,6,0,2,10,1,6,7,1,3,0] [0]],[0,1,2,-7,16395091433224053,-5,5113727128760320]⟩
def localLedger : Ledger := fun key => if key = (15,1106,23,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(5113727128760320,8610882487532388),(-2719696793371279,0),(12916323731298582,16395091433224053),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P15L1106S23O0
namespace FifthStrict.CloudRoute.Crop.P15L2006S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,10,1,6,7,8,0] [0],.land 15 2006 0 0],[0,1,-9,320288799739185]⟩
def localLedger : Ledger := fun key => if key = (15,2006,0,0) then some [(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(320288799739185,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2006S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2053S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2053 3 0,.corner [1,72057594037927936,6,0,5,10,1,4,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,12633574055749396]⟩
def localLedger : Ledger := fun key => if key = (15,2053,3,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(10763603109415485,12633574055749396),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2053S3O0
namespace FifthStrict.CloudRoute.Crop.P15L2053S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,10,1,4,7,8,12,2,1,5,1,1,10,1,0,0] [0],.land 15 2053 4 0,.corner [1,72057594037927936,6,0,5,10,1,4,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-6,-10601892177451508,2,-5,12668579634933021]⟩
def localLedger : Ledger := fun key => if key = (15,2053,4,0) then some [(0,4716158501352293),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10763603109415485,12668579634933021),(-10601892177451508,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2053S4O0
namespace FifthStrict.CloudRoute.Crop.P15L2053S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2053 5 0,.corner [1,72057594037927936,6,0,5,10,1,4,12,2,1,4,1,1,10,1,0,0] [0]],[0,1,-5,12817514034898134]⟩
def localLedger : Ledger := fun key => if key = (15,2053,5,0) then some [(4716158501352293,9432317002704587),(81353734148327062,83122293586334172),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10763603109415485,12817514034898134),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2053S5O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32948422108915968,6,10,1,11,4,12,0,2,0,3,1,1,1,1,0,0,39109171929011968,6,10,1,11,4,9,0,2,0,3,1,1,1,1,0,0] [12,0,0],.land 15 2393 2 0,.corner [2,32948422108915968,6,10,1,11,4,12,0,2,0,3,1,1,1,1,0,0,39109171929011968,6,10,1,11,4,9,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,9,0,5,10,1,4,7,2,2,5,1,1,10,1,0,0] [0]],[0,1,0,-7,16295780936545040,-6,-19488450446526380,2,-5,14657089646914965,3,-4,-11575623739508597]⟩
def localLedger : Ledger := fun key => if key = (15,2393,2,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-11575623739508597),(12916323731298582,14657089646914965),(-19488450446526380,-16318180760227671),(8610882487532388,16295780936545040),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2393S2O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32948422108915968,6,10,1,11,4,12,0,2,0,3,1,1,1,1,0,0,39109171929011968,6,10,1,11,4,9,0,2,0,3,1,1,1,1,0,0] [12,0,0],.land 15 2393 4 0,.corner [2,32948422108915968,6,10,1,11,4,12,0,2,0,3,1,1,1,1,0,0,39109171929011968,6,10,1,11,4,9,0,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,5,1,4,7,0] [0]],[0,1,0,-7,16292239305798076,-6,-19485916180944066,2,-5,14656933281935903,3,-4,-11576051041041242]⟩
def localLedger : Ledger := fun key => if key = (15,2393,4,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-11576051041041242),(12916323731298582,14656933281935903),(-19485916180944066,-16318180760227671),(8610882487532388,16292239305798076),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2393S4O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2393 9 0,.corner [1,72057594037927936,7,9,0,10,1,6,4,12,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,15170675104388714]⟩
def localLedger : Ledger := fun key => if key = (15,2393,9,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,15170675104388714),(-10878787173485114,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2393S9O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2393 10 0,.corner [1,72057594037927936,5,0,10,1,6,4,0] [0]],[0,1,-7,15170510813074308]⟩
def localLedger : Ledger := fun key => if key = (15,2393,10,0) then some [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(8610882487532388,15170510813074308),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2393S10O0
namespace FifthStrict.CloudRoute.Crop.P15L2401S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(1768559438007110,3537118876014220),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 15 2401 0 0,.corner [1,72057594037927936,7,0,10,1,6,4,7,12,1,1,0] [0]],[0,1,-7,16088425121637737]⟩
def localLedger : Ledger := fun key => if key = (15,2401,0,0) then some [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(1768559438007110,3537118876014220),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(12916323731298582,16088425121637737),(-5439393586742557,0),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P15L2401S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0015Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P15L1106S16O0.localLedger,P15L1106S16O0.packet,P15L1106S16O0.box),(P15L1106S17O0.localLedger,P15L1106S17O0.packet,P15L1106S17O0.box),(P15L1106S18O0.localLedger,P15L1106S18O0.packet,P15L1106S18O0.box),(P15L1106S20O0.localLedger,P15L1106S20O0.packet,P15L1106S20O0.box),(P15L1106S21O0.localLedger,P15L1106S21O0.packet,P15L1106S21O0.box),(P15L1106S22O0.localLedger,P15L1106S22O0.packet,P15L1106S22O0.box),(P15L1106S23O0.localLedger,P15L1106S23O0.packet,P15L1106S23O0.box),(P15L2006S0O0.localLedger,P15L2006S0O0.packet,P15L2006S0O0.box),(P15L2053S3O0.localLedger,P15L2053S3O0.packet,P15L2053S3O0.box),(P15L2053S4O0.localLedger,P15L2053S4O0.packet,P15L2053S4O0.box),(P15L2053S5O0.localLedger,P15L2053S5O0.packet,P15L2053S5O0.box),(P15L2393S2O0.localLedger,P15L2393S2O0.packet,P15L2393S2O0.box),(P15L2393S4O0.localLedger,P15L2393S4O0.packet,P15L2393S4O0.box),(P15L2393S9O0.localLedger,P15L2393S9O0.packet,P15L2393S9O0.box),(P15L2393S10O0.localLedger,P15L2393S10O0.packet,P15L2393S10O0.box),(P15L2401S0O0.localLedger,P15L2401S0O0.packet,P15L2401S0O0.box)]
private theorem batchOK_Part0015Block0004 : CropRoute.batchPackets batchRows_Part0015Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P15L1106S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S16O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S17O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S18O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S20O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S21O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S22O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S22O0
namespace FifthStrict.CloudRoute.Crop.P15L1106S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L1106S23O0
namespace FifthStrict.CloudRoute.Crop.P15L2006S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2006S0O0
namespace FifthStrict.CloudRoute.Crop.P15L2053S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2053S3O0
namespace FifthStrict.CloudRoute.Crop.P15L2053S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2053S4O0
namespace FifthStrict.CloudRoute.Crop.P15L2053S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2053S5O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2393S2O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2393S4O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2393S9O0
namespace FifthStrict.CloudRoute.Crop.P15L2393S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2393S10O0
namespace FifthStrict.CloudRoute.Crop.P15L2401S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0015Block0004 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0015Block0004 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P15L2401S0O0
