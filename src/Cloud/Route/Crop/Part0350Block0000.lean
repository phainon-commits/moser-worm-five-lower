import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P350L67S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 67 5 0,.corner [1,72057594037927936,9,0,2,3,10,1,11,6,4,7,2,1,6,1,1,3,1,2,2,5,1,1,1,1,0,0,0] [0]],[0,1,-7,8493588577109331]⟩
def localLedger : Ledger := fun key => if key = (350,67,5,0) then some [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8493588577109331),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L67S5O0
namespace FifthStrict.CloudRoute.Crop.P350L67S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 67 6 0,.corner [1,72057594037927936,7,0,2,3,1,11,4,7,1,1,0] [0],.corner [1,72057594037927936,9,0,9,2,3,1,11,6,4,7,1,8,0] [0]],[0,1,-9,4211267012390206,2,-7,8493545342552908]⟩
def localLedger : Ledger := fun key => if key = (350,67,6,0) then some [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8493545342552908),(0,2719696793371278),(0,4211267012390206)] else (none)
end FifthStrict.CloudRoute.Crop.P350L67S6O0
namespace FifthStrict.CloudRoute.Crop.P350L67S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 67 9 0,.corner [1,72057594037927936,7,0,2,3,1,11,4,7,1,1,0] [0]],[0,1,-9,4211267012390206]⟩
def localLedger : Ledger := fun key => if key = (350,67,9,0) then some [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4211267012390206)] else (none)
end FifthStrict.CloudRoute.Crop.P350L67S9O0
namespace FifthStrict.CloudRoute.Crop.P350L82S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 82 1 0,.corner [1,72057594037927936,9,0,2,3,10,1,11,6,4,7,2,1,6,1,1,3,1,2,2,5,1,1,1,1,0,0,0] [0]],[0,1,-7,8539484941055848]⟩
def localLedger : Ledger := fun key => if key = (350,82,1,0) then some [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8539484941055848),(2719696793371278,5439393586742556),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L82S1O0
namespace FifthStrict.CloudRoute.Crop.P350L406S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,10,1,11,6,4,7,0] [0],.land 350 406 0 0],[0,1,-9,2350667156160927]⟩
def localLedger : Ledger := fun key => if key = (350,406,0,0) then some [(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2350667156160927,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L406S0O0
namespace FifthStrict.CloudRoute.Crop.P350L406S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,10,1,11,6,4,7,0] [0],.land 350 406 1 0],[0,1,-9,2350410631126152]⟩
def localLedger : Ledger := fun key => if key = (350,406,1,0) then some [(0,1179039625338073),(119819901924981706,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,2719696793371278),(2350410631126152,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L406S1O0
namespace FifthStrict.CloudRoute.Crop.P350L407S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(119819901924981706,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(9687242798473936,9956332876209323),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,11,4,7,0] [0],.land 350 407 0 0],[0,1,-9,2462428484513753]⟩
def localLedger : Ledger := fun key => if key = (350,407,0,0) then some [(0,2358079250676146),(119819901924981706,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(9687242798473936,9956332876209323),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2462428484513753,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L407S0O0
namespace FifthStrict.CloudRoute.Crop.P350L440S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9149062643003162),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0],.land 350 440 0 0],[0,1,-7,4844420517954849]⟩
def localLedger : Ledger := fun key => if key = (350,440,0,0) then some [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,9149062643003162),(-2719696793371279,0),(4844420517954849,8610882487532388),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L440S0O0
namespace FifthStrict.CloudRoute.Crop.P350L441S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0],.land 350 441 0 0],[0,1,-7,4844420517954849]⟩
def localLedger : Ledger := fun key => if key = (350,441,0,0) then some [(0,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,9149062643003162),(-2719696793371279,0),(4844420517954849,8610882487532388),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L441S0O0
namespace FifthStrict.CloudRoute.Crop.P350L518S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 518 3 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-5,3494557682507001]⟩
def localLedger : Ledger := fun key => if key = (350,518,3,0) then some [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,3494557682507001),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L518S3O0
namespace FifthStrict.CloudRoute.Crop.P350L518S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 518 8 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-5,2626628285775802]⟩
def localLedger : Ledger := fun key => if key = (350,518,8,0) then some [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,2626628285775802),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L518S8O0
namespace FifthStrict.CloudRoute.Crop.P350L518S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 518 9 0,.corner [1,72057594037927936,5,0,8,1,11,4,0] [0]],[0,1,-5,1921157058258753]⟩
def localLedger : Ledger := fun key => if key = (350,518,9,0) then some [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(0,1921157058258753),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L518S9O0
namespace FifthStrict.CloudRoute.Crop.P350L657S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0],.land 350 657 11 0],[0,1,-7,64751674578422,0,-5,5687028155565181]⟩
def localLedger : Ledger := fun key => if key = (350,657,11,0) then some [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,5687028155565181),(-5439393586742557,0),(64751674578422,4305441243766194),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L657S11O0
namespace FifthStrict.CloudRoute.Crop.P350L657S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 657 23 0,.corner [1,72057594037927936,6,0,8,5,1,11,4,0] [0]],[0,1,-5,8551331209515684]⟩
def localLedger : Ledger := fun key => if key = (350,657,23,0) then some [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8551331209515684),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L657S23O0
namespace FifthStrict.CloudRoute.Crop.P350L667S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,8,1,11,4,0] [0],.land 350 667 10 0,.corner [1,72057594037927936,6,0,9,8,1,11,4,2,2,5,1,1,1,1,0,0] [0]],[0,1,-7,4363058495958921,2,-5,12475368005159423]⟩
def localLedger : Ledger := fun key => if key = (350,667,10,0) then some [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12475368005159423),(-5439393586742557,0),(4363058495958921,8610882487532388),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L667S10O0
namespace FifthStrict.CloudRoute.Crop.P350L671S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 350 671 2 0,.corner [1,72057594037927936,7,0,9,10,1,11,4,7,2,2,5,1,1,1,1,0,0] [0]],[0,1,-5,17112370738676097]⟩
def localLedger : Ledger := fun key => if key = (350,671,2,0) then some [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,17112370738676097),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P350L671S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0350Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P350L67S5O0.localLedger,P350L67S5O0.packet,P350L67S5O0.box),(P350L67S6O0.localLedger,P350L67S6O0.packet,P350L67S6O0.box),(P350L67S9O0.localLedger,P350L67S9O0.packet,P350L67S9O0.box),(P350L82S1O0.localLedger,P350L82S1O0.packet,P350L82S1O0.box),(P350L406S0O0.localLedger,P350L406S0O0.packet,P350L406S0O0.box),(P350L406S1O0.localLedger,P350L406S1O0.packet,P350L406S1O0.box),(P350L407S0O0.localLedger,P350L407S0O0.packet,P350L407S0O0.box),(P350L440S0O0.localLedger,P350L440S0O0.packet,P350L440S0O0.box),(P350L441S0O0.localLedger,P350L441S0O0.packet,P350L441S0O0.box),(P350L518S3O0.localLedger,P350L518S3O0.packet,P350L518S3O0.box),(P350L518S8O0.localLedger,P350L518S8O0.packet,P350L518S8O0.box),(P350L518S9O0.localLedger,P350L518S9O0.packet,P350L518S9O0.box),(P350L657S11O0.localLedger,P350L657S11O0.packet,P350L657S11O0.box),(P350L657S23O0.localLedger,P350L657S23O0.packet,P350L657S23O0.box),(P350L667S10O0.localLedger,P350L667S10O0.packet,P350L667S10O0.box),(P350L671S2O0.localLedger,P350L671S2O0.packet,P350L671S2O0.box)]
private theorem batchOK_Part0350Block0000 : CropRoute.batchPackets batchRows_Part0350Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P350L67S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L67S5O0
namespace FifthStrict.CloudRoute.Crop.P350L67S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L67S6O0
namespace FifthStrict.CloudRoute.Crop.P350L67S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L67S9O0
namespace FifthStrict.CloudRoute.Crop.P350L82S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L82S1O0
namespace FifthStrict.CloudRoute.Crop.P350L406S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L406S0O0
namespace FifthStrict.CloudRoute.Crop.P350L406S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L406S1O0
namespace FifthStrict.CloudRoute.Crop.P350L407S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L407S0O0
namespace FifthStrict.CloudRoute.Crop.P350L440S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L440S0O0
namespace FifthStrict.CloudRoute.Crop.P350L441S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L441S0O0
namespace FifthStrict.CloudRoute.Crop.P350L518S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L518S3O0
namespace FifthStrict.CloudRoute.Crop.P350L518S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L518S8O0
namespace FifthStrict.CloudRoute.Crop.P350L518S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L518S9O0
namespace FifthStrict.CloudRoute.Crop.P350L657S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L657S11O0
namespace FifthStrict.CloudRoute.Crop.P350L657S23O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L657S23O0
namespace FifthStrict.CloudRoute.Crop.P350L667S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L667S10O0
namespace FifthStrict.CloudRoute.Crop.P350L671S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0350Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0350Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P350L671S2O0
