import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P737L1237S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,1,5,10,2,0,3,1,1,2,1,0,0] [0],.land 737 1237 9 0],[0,1,-5,-8217607991944067]⟩
def localLedger : Ledger := fun key => if key = (737,1237,9,0) then some [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8217607991944067,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1237S9O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(198078657056796327,205152894808824767),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,12,9,3,4,1,4,0] [2,10,0,9,6,0,1,0,0,0,0],.corner [1,72057594037927936,7,0,11,7,12,9,3,4,1,5,0] [10,0,0]],[0,1,-3,201615775932810547]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L1284S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(198078657056796327,205152894808824767),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-17221764975064777,-12916323731298583)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,11,12,9,3,4,0] [0],.land 737 1284 1 0],[0,1,-9,-16021661599033776]⟩
def localLedger : Ledger := fun key => if key = (737,1284,1,0) then some [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(198078657056796327,205152894808824767),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-16021661599033776,-12916323731298583)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1284S1O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,11,7,8,3,4,0] [0],.corner [1,72057594037927936,8,0,11,7,12,9,8,3,4,2,3,7,1,1,9,1,0,0] [0],.corner [2,57140841195047936,7,8,3,5,0,6,2,7,2,0,3,1,1,3,1,0,0,14916752842880000,7,8,1,5,0,6,2,7,2,0,3,1,1,1,1,0,0] [0]],[0,1,2,-6,13598483966856391,-8,-2719696793371279,0,-3,222838489188895868]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L1284S10O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,8,3,10,11,2,0,3,1,1,6,1,0,0] [10,6,0,2,0,0,0],.corner [1,72057594037927936,8,0,6,7,8,3,4,10,11,2,1,5,1,1,7,1,0,0] [0],.corner [2,57140841195047936,7,8,3,5,0,6,2,7,2,0,3,1,1,3,1,0,0,14916752842880000,7,8,1,5,0,6,2,7,2,0,3,1,1,1,1,0,0] [0],.corner [1,72057594037927936,7,0,6,7,8,3,4,10,2,0,3,1,1,6,1,0,0] [0]],[0,1,2,-1,68384298269608258,2,-6,12238635570170752,2,-6,13598483966856391,3,2,-1,68384298269608258,2,-6,12238635570170752,2,-6,13598483966856391,-8,-2719696793371279,-3,215764251436867428]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L1284S18O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,8,3,10,11,2,0,3,1,1,6,1,0,0] [0],.corner [1,72057594037927936,7,0,6,7,8,3,4,10,2,0,3,1,1,6,1,0,0] [0]],[0,1,-3,215764251436867428]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L1284S19O0
namespace FifthStrict.CloudRoute.Crop.P737L1316S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,75458536021636699),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-8072702332061615),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,1,3,4,0,6,2,7,2,0,3,1,1,3,1,0,0] [0],.land 737 1316 0 0,.corner [1,72057594037927936,5,0,6,2,3,10,0] [0]],[0,1,0,-9,-2824425660833972,-6,7474415334524102,2,-4,19399599109621973]⟩
def localLedger : Ledger := fun key => if key = (737,1316,0,0) then some [(70742377520284405,75458536021636699),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(16318180760227669,19399599109621973),(-8610882487532389,-8072702332061615),(7474415334524102,10878787173485113),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,-2824425660833972)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1316S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1523S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,5,10,0] [0],.land 737 1523 0 0],[0,1,-5,-8400480798125103]⟩
def localLedger : Ledger := fun key => if key = (737,1523,0,0) then some [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8400480798125103,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1523S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1570S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 1570 2 0,.corner [1,72057594037927936,5,0,2,1,5,10,0] [0],.corner [1,72057594037927936,6,0,11,2,1,5,10,2,2,5,1,1,1,1,0,0] [0]],[0,1,-9,-71597866587965,2,-7,-6937634537529544]⟩
def localLedger : Ledger := fun key => if key = (737,1570,2,0) then some [(57772941641565597,58951981266903670),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-6937634537529544),(-5439393586742557,-2719696793371279),(-4305441243766195,-71597866587965)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1570S2O0
namespace FifthStrict.CloudRoute.Crop.P737L1578S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 1578 1 0,.corner [1,72057594037927936,5,0,2,1,5,10,0] [0]],[0,1,-9,-71597866587965,1,-7,-6493001712366629]⟩
def localLedger : Ledger := fun key => if key = (737,1578,1,0) then some [(57772941641565597,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-6493001712366629),(-5439393586742557,-2719696793371279),(-4305441243766195,-71597866587965)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1578S1O0
namespace FifthStrict.CloudRoute.Crop.P737L1578S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 1578 2 0,.corner [1,72057594037927936,5,0,2,1,5,10,0] [0],.corner [1,72057594037927936,6,0,11,2,1,5,10,2,2,5,1,1,1,1,0,0] [0]],[0,1,-9,-181109556854928,2,-7,-7060546057983799]⟩
def localLedger : Ledger := fun key => if key = (737,1578,2,0) then some [(57772941641565597,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-8610882487532389,-7060546057983799),(-5439393586742557,-2719696793371279),(-4305441243766195,-181109556854928)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1578S2O0
namespace FifthStrict.CloudRoute.Crop.P737L1663S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 1663 0 0,.corner [1,72057594037927936,7,0,2,7,1,5,10,11,2,1,4,1,1,7,1,0,0] [0],.corner [1,72057594037927936,7,0,11,2,7,1,5,10,2,2,5,1,1,7,1,0,0] [0]],[0,1,-9,-1051427662828485,2,-7,-7205502878758018,2,-6,3522670952820899]⟩
def localLedger : Ledger := fun key => if key = (737,1663,0,0) then some [(57772941641565597,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,3522670952820899),(-8610882487532389,-7205502878758018),(-5439393586742557,-2719696793371279),(-4305441243766195,-1051427662828485)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1663S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1780S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 737 1780 0 0,.corner [1,72057594037927936,6,0,2,12,1,5,10,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-6666674204940902]⟩
def localLedger : Ledger := fun key => if key = (737,1780,0,0) then some [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6666674204940902),(-2719696793371279,0),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1780S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1780S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 1780 1 0,.corner [1,72057594037927936,6,0,2,7,1,5,10,0] [0],.corner [1,72057594037927936,5,0,2,1,5,10,0] [0]],[0,1,-9,-68407876899906,2,-7,-6827271126501054]⟩
def localLedger : Ledger := fun key => if key = (737,1780,1,0) then some [(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-6827271126501054),(-5439393586742557,0),(-4305441243766195,-68407876899906)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1780S1O0
namespace FifthStrict.CloudRoute.Crop.P737L1780S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 737 1780 3 0,.corner [1,72057594037927936,7,0,2,7,12,1,5,10,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,1,5,10,1,1,0] [0]],[0,1,-7,-6827270405925113,2,-6,4960765429864428]⟩
def localLedger : Ledger := fun key => if key = (737,1780,3,0) then some [(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,4960765429864428),(-8610882487532389,-6827270405925113),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P737L1780S3O0
namespace FifthStrict.CloudRoute.Crop.P737L1784S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,328952055469322472),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,11,0,2,7,9,1,5,10,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,11,2,1,5,10,0] [0]],[0,1,-3,208690013684838987]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P737L1784S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0737Block0009 : List (Ledger × CropRoute.Packet × Box) := [(P737L1237S9O0.localLedger,P737L1237S9O0.packet,P737L1237S9O0.box),(P737L1284S0O0.localLedger,P737L1284S0O0.packet,P737L1284S0O0.box),(P737L1284S1O0.localLedger,P737L1284S1O0.packet,P737L1284S1O0.box),(P737L1284S10O0.localLedger,P737L1284S10O0.packet,P737L1284S10O0.box),(P737L1284S18O0.localLedger,P737L1284S18O0.packet,P737L1284S18O0.box),(P737L1284S19O0.localLedger,P737L1284S19O0.packet,P737L1284S19O0.box),(P737L1316S0O0.localLedger,P737L1316S0O0.packet,P737L1316S0O0.box),(P737L1523S0O0.localLedger,P737L1523S0O0.packet,P737L1523S0O0.box),(P737L1570S2O0.localLedger,P737L1570S2O0.packet,P737L1570S2O0.box),(P737L1578S1O0.localLedger,P737L1578S1O0.packet,P737L1578S1O0.box),(P737L1578S2O0.localLedger,P737L1578S2O0.packet,P737L1578S2O0.box),(P737L1663S0O0.localLedger,P737L1663S0O0.packet,P737L1663S0O0.box),(P737L1780S0O0.localLedger,P737L1780S0O0.packet,P737L1780S0O0.box),(P737L1780S1O0.localLedger,P737L1780S1O0.packet,P737L1780S1O0.box),(P737L1780S3O0.localLedger,P737L1780S3O0.packet,P737L1780S3O0.box),(P737L1784S0O0.localLedger,P737L1784S0O0.packet,P737L1784S0O0.box)]
private theorem batchOK_Part0737Block0009 : CropRoute.batchPackets batchRows_Part0737Block0009 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P737L1237S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1237S9O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1284S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1284S1O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1284S10O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1284S18O0
namespace FifthStrict.CloudRoute.Crop.P737L1284S19O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1284S19O0
namespace FifthStrict.CloudRoute.Crop.P737L1316S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1316S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1523S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1523S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1570S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1570S2O0
namespace FifthStrict.CloudRoute.Crop.P737L1578S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1578S1O0
namespace FifthStrict.CloudRoute.Crop.P737L1578S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1578S2O0
namespace FifthStrict.CloudRoute.Crop.P737L1663S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1663S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1780S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1780S0O0
namespace FifthStrict.CloudRoute.Crop.P737L1780S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1780S1O0
namespace FifthStrict.CloudRoute.Crop.P737L1780S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1780S3O0
namespace FifthStrict.CloudRoute.Crop.P737L1784S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0737Block0009 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0737Block0009 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P737L1784S0O0
