import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L9878S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9878 1 0,.corner [1,72057594037927936,8,9,0,2,10,1,6,4,12,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,12433385809721046]⟩
def localLedger : Ledger := fun key => if key = (270,9878,1,0) then some [(0,1179039625338073),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4079545190056918),(10763603109415485,12433385809721046),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9878S1O0
namespace FifthStrict.CloudRoute.Crop.P270L9878S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,10,1,6,4,0] [0],.land 270 9878 2 0,.corner [1,72057594037927936,6,0,10,1,6,4,12,1,1,0] [0]],[0,1,-9,3287388496768256,2,-7,12087027293034878]⟩
def localLedger : Ledger := fun key => if key = (270,9878,2,0) then some [(0,1179039625338073),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12087027293034878),(-2719696793371279,0),(3287388496768256,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9878S2O0
namespace FifthStrict.CloudRoute.Crop.P270L9886S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,5,1,11,6,4,12,2,2,6,1,1,1,1,0,0] [0],.land 270 9886 0 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,2,-7,12634227618127320,-7,11369755193342237]⟩
def localLedger : Ledger := fun key => if key = (270,9886,0,0) then some [(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4419507289228328),(11369755193342237,12634227618127320),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9886S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9892S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 270 9892 3 0],[0,1,-9,3275720931141634,0,-7,12480489858943639]⟩
def localLedger : Ledger := fun key => if key = (270,9892,3,0) then some [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,12480489858943639),(-2719696793371279,0),(3275720931141634,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9892S3O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11898673470999344,-11558711371827934),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9900 0 0,.corner [1,72057594037927936,7,0,9,1,11,6,4,12,2,2,6,1,1,11,1,0,0] [0]],[0,1,-7,12579253438483904]⟩
def localLedger : Ledger := fun key => if key = (270,9900,0,0) then some [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11898673470999344,-11558711371827934),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12579253438483904),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9900S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9900 1 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12431917996530493]⟩
def localLedger : Ledger := fun key => if key = (270,9900,1,0) then some [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12431917996530493),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9900S1O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9900 2 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12636112644787352]⟩
def localLedger : Ledger := fun key => if key = (270,9900,2,0) then some [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12636112644787352),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9900S2O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9900 3 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12431891335220699]⟩
def localLedger : Ledger := fun key => if key = (270,9900,3,0) then some [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12431891335220699),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9900S3O0
namespace FifthStrict.CloudRoute.Crop.P270L9905S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9905 0 0,.corner [1,72057594037927936,8,0,9,1,11,6,4,7,12,2,2,6,1,1,11,1,0,0] [0]],[0,1,-7,12908387307891246]⟩
def localLedger : Ledger := fun key => if key = (270,9905,0,0) then some [(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12908387307891246),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9905S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-5099431487571148),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9909 0 0,.corner [1,72057594037927936,6,0,10,1,6,4,7,1,3,0] [0]],[0,1,-7,12726553572216236]⟩
def localLedger : Ledger := fun key => if key = (270,9909,0,0) then some [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-5099431487571148),(10763603109415485,12726553572216236),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9909S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9909 1 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12818883849760795]⟩
def localLedger : Ledger := fun key => if key = (270,9909,1,0) then some [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12818883849760795),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9909S1O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9909 2 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12617195364624575]⟩
def localLedger : Ledger := fun key => if key = (270,9909,2,0) then some [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12617195364624575),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9909S2O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9909 3 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12818871599969809]⟩
def localLedger : Ledger := fun key => if key = (270,9909,3,0) then some [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12818871599969809),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9909S3O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9909 4 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12617174467922304]⟩
def localLedger : Ledger := fun key => if key = (270,9909,4,0) then some [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12617174467922304),(-2719696793371279,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9909S4O0
namespace FifthStrict.CloudRoute.Crop.P270L9911S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9911 0 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12251853995365055]⟩
def localLedger : Ledger := fun key => if key = (270,9911,0,0) then some [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12251853995365055),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9911S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9911S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 9911 1 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-7,12459789873904364]⟩
def localLedger : Ledger := fun key => if key = (270,9911,1,0) then some [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12459789873904364),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L9911S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0044 : List (Ledger × CropRoute.Packet × Box) := [(P270L9878S1O0.localLedger,P270L9878S1O0.packet,P270L9878S1O0.box),(P270L9878S2O0.localLedger,P270L9878S2O0.packet,P270L9878S2O0.box),(P270L9886S0O0.localLedger,P270L9886S0O0.packet,P270L9886S0O0.box),(P270L9892S3O0.localLedger,P270L9892S3O0.packet,P270L9892S3O0.box),(P270L9900S0O0.localLedger,P270L9900S0O0.packet,P270L9900S0O0.box),(P270L9900S1O0.localLedger,P270L9900S1O0.packet,P270L9900S1O0.box),(P270L9900S2O0.localLedger,P270L9900S2O0.packet,P270L9900S2O0.box),(P270L9900S3O0.localLedger,P270L9900S3O0.packet,P270L9900S3O0.box),(P270L9905S0O0.localLedger,P270L9905S0O0.packet,P270L9905S0O0.box),(P270L9909S0O0.localLedger,P270L9909S0O0.packet,P270L9909S0O0.box),(P270L9909S1O0.localLedger,P270L9909S1O0.packet,P270L9909S1O0.box),(P270L9909S2O0.localLedger,P270L9909S2O0.packet,P270L9909S2O0.box),(P270L9909S3O0.localLedger,P270L9909S3O0.packet,P270L9909S3O0.box),(P270L9909S4O0.localLedger,P270L9909S4O0.packet,P270L9909S4O0.box),(P270L9911S0O0.localLedger,P270L9911S0O0.packet,P270L9911S0O0.box),(P270L9911S1O0.localLedger,P270L9911S1O0.packet,P270L9911S1O0.box)]
private theorem batchOK_Part0270Block0044 : CropRoute.batchPackets batchRows_Part0270Block0044 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L9878S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9878S1O0
namespace FifthStrict.CloudRoute.Crop.P270L9878S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9878S2O0
namespace FifthStrict.CloudRoute.Crop.P270L9886S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9886S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9892S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9892S3O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9900S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9900S1O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9900S2O0
namespace FifthStrict.CloudRoute.Crop.P270L9900S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9900S3O0
namespace FifthStrict.CloudRoute.Crop.P270L9905S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9905S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9909S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9909S1O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9909S2O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9909S3O0
namespace FifthStrict.CloudRoute.Crop.P270L9909S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9909S4O0
namespace FifthStrict.CloudRoute.Crop.P270L9911S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9911S0O0
namespace FifthStrict.CloudRoute.Crop.P270L9911S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0044 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0044 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L9911S1O0
