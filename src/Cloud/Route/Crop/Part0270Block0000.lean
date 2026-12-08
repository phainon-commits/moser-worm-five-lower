import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L28S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-12238635570170754,-10878787173485114),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,8,5,1,4,7,2,0,3,1,1,2,1,0,0] [0],.land 270 28 0 0,.corner [1,72057594037927936,8,9,2,8,5,10,1,4,7,2,0,4,1,1,2,1,0,0] [6,0,2,0,0],.corner [1,72057594037927936,7,9,2,8,10,1,4,7,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,26392534968271,2,3,-2,134410517288540364,-5,1123359156076847]⟩
def localLedger : Ledger := fun key => if key = (270,28,0,0) then some [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,1123359156076847),(-27196967933712784,-21757574346970227),(26392534968271,4305441243766194),(-12238635570170754,-10878787173485114),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L28S0O0
namespace FifthStrict.CloudRoute.Crop.P270L28S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-13598483966856393,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,8,5,1,4,7,2,0,4,1,1,2,1,0,0] [0],.land 270 28 1 0,.corner [1,72057594037927936,5,9,8,1,4,7,0] [0]],[0,1,-7,4129380762525503,2,-5,7773967399851054]⟩
def localLedger : Ledger := fun key => if key = (270,28,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(4305441243766194,7773967399851054),(-27196967933712784,-21757574346970227),(4129380762525503,8610882487532388),(-13598483966856393,-10878787173485114),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L28S1O0
namespace FifthStrict.CloudRoute.Crop.P270L28S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-32636361520455340,-27196967933712784),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,65216737927509760,4,2,1,4,12,0,6840856110418176,5,7,9,10,1,6,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L28S2O0
namespace FifthStrict.CloudRoute.Crop.P270L80S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 80 0 0,.corner [1,72057594037927936,8,9,2,8,5,1,11,4,12,2,2,6,1,1,5,1,0,0] [0]],[0,1,-5,8160841019360987]⟩
def localLedger : Ledger := fun key => if key = (270,80,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8160841019360987),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L80S0O0
namespace FifthStrict.CloudRoute.Crop.P270L80S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 80 1 0,.corner [1,72057594037927936,6,9,2,8,1,4,12,2,2,4,1,1,1,1,0,0] [0]],[0,1,-5,7775363876023509]⟩
def localLedger : Ledger := fun key => if key = (270,80,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,7775363876023509),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L80S1O0
namespace FifthStrict.CloudRoute.Crop.P270L80S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,1,6,4,7,12,2,0,4,1,1,2,1,0,0] [0],.land 270 80 3 0],[0,1,-5,4367998764606161]⟩
def localLedger : Ledger := fun key => if key = (270,80,3,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4367998764606161,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L80S3O0
namespace FifthStrict.CloudRoute.Crop.P270L80S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,2,1,6,4,12,1,2,0] [0],.land 270 80 4 0,.corner [1,72057594037927936,6,9,2,1,6,4,12,2,2,5,1,1,6,1,0,0] [0]],[0,1,2,-7,12672436877941872,-5,5609409876995345]⟩
def localLedger : Ledger := fun key => if key = (270,80,4,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-27196967933712784,-21757574346970227),(5609409876995345,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12672436877941872),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L80S4O0
namespace FifthStrict.CloudRoute.Crop.P270L197S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-11558711371827934,-10878787173485114),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,5,1,4,12,0] [0],.land 270 197 0 0],[0,1,-7,9543828010212129]⟩
def localLedger : Ledger := fun key => if key = (270,197,0,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(9543828010212129,12916323731298582),(-11558711371827934,-10878787173485114),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L197S0O0
namespace FifthStrict.CloudRoute.Crop.P270L197S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0],.land 270 197 1 0,.corner [4,49059684263932672,5,9,0,1,4,12,0,12545384637007872,4,9,1,4,12,0,1748477467230976,5,9,10,1,4,12,0,8704047669756416,5,9,2,1,4,12,0] [0]],[0,1,-7,8866297835359227,2,-5,11822707067736832]⟩
def localLedger : Ledger := fun key => if key = (270,197,1,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10763603109415485,11822707067736832),(-21757574346970227,-16318180760227671),(8866297835359227,12916323731298582),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L197S1O0
namespace FifthStrict.CloudRoute.Crop.P270L325S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,5,1,4,7,12,1,3,0] [0],.land 270 325 0 0],[0,1,-7,5397108028833279]⟩
def localLedger : Ledger := fun key => if key = (270,325,0,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(5397108028833279,8610882487532388),(-11558711371827934,-10878787173485114),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L325S0O0
namespace FifthStrict.CloudRoute.Crop.P270L344S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 344 0 0,.corner [1,72057594037927936,7,9,8,5,1,4,7,12,2,1,4,1,1,5,1,0,0] [0]],[0,1,-5,7943181689082201]⟩
def localLedger : Ledger := fun key => if key = (270,344,0,0) then some [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,7943181689082201),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-11558711371827934,-10878787173485114),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L344S0O0
namespace FifthStrict.CloudRoute.Crop.P270L344S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 344 1 0,.corner [1,72057594037927936,6,9,8,1,4,7,12,2,1,4,1,1,1,1,0,0] [0]],[0,1,-5,7752762291077572]⟩
def localLedger : Ledger := fun key => if key = (270,344,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,7752762291077572),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L344S1O0
namespace FifthStrict.CloudRoute.Crop.P270L344S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 344 2 0,.corner [1,72057594037927936,6,9,8,1,4,7,12,1,1,0] [0]],[0,1,-7,5778150747833663,2,-5,6258979543633711]⟩
def localLedger : Ledger := fun key => if key = (270,344,2,0) then some [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6258979543633711),(-21757574346970227,-16318180760227671),(5778150747833663,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L344S2O0
namespace FifthStrict.CloudRoute.Crop.P270L344S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 344 4 0],[0,1,-5,4529722666937066]⟩
def localLedger : Ledger := fun key => if key = (270,344,4,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4529722666937066,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L344S4O0
namespace FifthStrict.CloudRoute.Crop.P270L344S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 344 5 0],[0,1,-5,4981089994838765]⟩
def localLedger : Ledger := fun key => if key = (270,344,5,0) then some [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4981089994838765,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L344S5O0
namespace FifthStrict.CloudRoute.Crop.P270L344S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 344 6 0,.corner [1,72057594037927936,7,9,2,1,6,4,7,12,2,2,5,1,1,6,1,0,0] [0]],[0,1,2,-7,12269853261779790,-5,5985581502638765]⟩
def localLedger : Ledger := fun key => if key = (270,344,6,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(5985581502638765,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12269853261779790),(-12238635570170754,-10878787173485114),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L344S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P270L28S0O0.localLedger,P270L28S0O0.packet,P270L28S0O0.box),(P270L28S1O0.localLedger,P270L28S1O0.packet,P270L28S1O0.box),(P270L28S2O0.localLedger,P270L28S2O0.packet,P270L28S2O0.box),(P270L80S0O0.localLedger,P270L80S0O0.packet,P270L80S0O0.box),(P270L80S1O0.localLedger,P270L80S1O0.packet,P270L80S1O0.box),(P270L80S3O0.localLedger,P270L80S3O0.packet,P270L80S3O0.box),(P270L80S4O0.localLedger,P270L80S4O0.packet,P270L80S4O0.box),(P270L197S0O0.localLedger,P270L197S0O0.packet,P270L197S0O0.box),(P270L197S1O0.localLedger,P270L197S1O0.packet,P270L197S1O0.box),(P270L325S0O0.localLedger,P270L325S0O0.packet,P270L325S0O0.box),(P270L344S0O0.localLedger,P270L344S0O0.packet,P270L344S0O0.box),(P270L344S1O0.localLedger,P270L344S1O0.packet,P270L344S1O0.box),(P270L344S2O0.localLedger,P270L344S2O0.packet,P270L344S2O0.box),(P270L344S4O0.localLedger,P270L344S4O0.packet,P270L344S4O0.box),(P270L344S5O0.localLedger,P270L344S5O0.packet,P270L344S5O0.box),(P270L344S6O0.localLedger,P270L344S6O0.packet,P270L344S6O0.box)]
private theorem batchOK_Part0270Block0000 : CropRoute.batchPackets batchRows_Part0270Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L28S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L28S0O0
namespace FifthStrict.CloudRoute.Crop.P270L28S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L28S1O0
namespace FifthStrict.CloudRoute.Crop.P270L28S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L28S2O0
namespace FifthStrict.CloudRoute.Crop.P270L80S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L80S0O0
namespace FifthStrict.CloudRoute.Crop.P270L80S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L80S1O0
namespace FifthStrict.CloudRoute.Crop.P270L80S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L80S3O0
namespace FifthStrict.CloudRoute.Crop.P270L80S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L80S4O0
namespace FifthStrict.CloudRoute.Crop.P270L197S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L197S0O0
namespace FifthStrict.CloudRoute.Crop.P270L197S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L197S1O0
namespace FifthStrict.CloudRoute.Crop.P270L325S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L325S0O0
namespace FifthStrict.CloudRoute.Crop.P270L344S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L344S0O0
namespace FifthStrict.CloudRoute.Crop.P270L344S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L344S1O0
namespace FifthStrict.CloudRoute.Crop.P270L344S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L344S2O0
namespace FifthStrict.CloudRoute.Crop.P270L344S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L344S4O0
namespace FifthStrict.CloudRoute.Crop.P270L344S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L344S5O0
namespace FifthStrict.CloudRoute.Crop.P270L344S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L344S6O0
