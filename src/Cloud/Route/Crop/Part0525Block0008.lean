import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P525L2105S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 2105 0 0,.corner [1,72057594037927936,5,9,2,10,1,5,0] [0]],[0,1,-7,1386749117835864]⟩
def localLedger : Ledger := fun key => if key = (525,2105,0,0) then some [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,1386749117835864),(-8159090380113836,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2105S0O0
namespace FifthStrict.CloudRoute.Crop.P525L2105S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 525 2105 1 0,.corner [1,72057594037927936,5,9,2,1,3,5,0] [0]],[0,1,-7,2144120548034671]⟩
def localLedger : Ledger := fun key => if key = (525,2105,1,0) then some [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,2144120548034671),(-10878787173485114,-5439393586742557),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2105S1O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(0,4305441243766194),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,8,5,4,2,1,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,3,4,1,3,0] [0],.land 525 2120 0 0,.corner [1,72057594037927936,8,0,9,6,2,10,1,3,4,1,6,0] [0]],[0,1,2,-9,-2453393182797338,3,-5,3370823264328833,-5,1530821071355296]⟩
def localLedger : Ledger := fun key => if key = (525,2120,0,0) then some [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(1530821071355296,3370823264328833),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-2453393182797338,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2120S0O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(0,4305441243766194),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,8,4,1,5,0] [0],.corner [1,72057594037927936,7,0,9,2,10,1,3,4,1,3,0] [0],.land 525 2120 1 0,.corner [1,72057594037927936,8,0,9,6,2,10,1,3,4,1,6,0] [0]],[0,1,2,-9,-1297572080606405,3,-5,2901968999506009,-5,2209034352199678]⟩
def localLedger : Ledger := fun key => if key = (525,2120,1,0) then some [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(2209034352199678,2901968999506009),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(-1297572080606405,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2120S1O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(0,4305441243766194),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,8,5,0] [0],.land 525 2120 2 0,.corner [1,72057594037927936,8,0,9,2,7,10,1,3,4,2,2,6,1,1,7,1,0,0] [0]],[0,1,2,-5,4119043380084823,-5,827618937474502]⟩
def localLedger : Ledger := fun key => if key = (525,2120,2,0) then some [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10538825074313705,-10198862975142295),(827618937474502,4119043380084823),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2120S2O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(0,4305441243766194),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,8,5,0] [0],.land 525 2120 3 0,.corner [1,72057594037927936,8,0,9,2,7,10,1,3,4,2,2,6,1,1,7,1,0,0] [0]],[0,1,2,-5,4116049387052547,-5,828027504032697]⟩
def localLedger : Ledger := fun key => if key = (525,2120,3,0) then some [(58951981266903670,60131020892241743),(335142013502347357,336026293221350912),(0,7074237752028440),(-10878787173485114,-10538825074313705),(828027504032697,4116049387052547),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2120S3O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(-10878787173485114,-10198862975142295),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,2,10,1,8,5,2,2,6,1,1,2,1,0,0] [0],.land 525 2120 4 0],[0,1,-5,521570159469091]⟩
def localLedger : Ledger := fun key => if key = (525,2120,4,0) then some [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(-10878787173485114,-10198862975142295),(521570159469091,4305441243766194),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P525L2120S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0525Block0008 : List (Ledger × CropRoute.Packet × Box) := [(P525L2105S0O0.localLedger,P525L2105S0O0.packet,P525L2105S0O0.box),(P525L2105S1O0.localLedger,P525L2105S1O0.packet,P525L2105S1O0.box),(P525L2120S0O0.localLedger,P525L2120S0O0.packet,P525L2120S0O0.box),(P525L2120S1O0.localLedger,P525L2120S1O0.packet,P525L2120S1O0.box),(P525L2120S2O0.localLedger,P525L2120S2O0.packet,P525L2120S2O0.box),(P525L2120S3O0.localLedger,P525L2120S3O0.packet,P525L2120S3O0.box),(P525L2120S4O0.localLedger,P525L2120S4O0.packet,P525L2120S4O0.box)]
private theorem batchOK_Part0525Block0008 : CropRoute.batchPackets batchRows_Part0525Block0008 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P525L2105S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2105S0O0
namespace FifthStrict.CloudRoute.Crop.P525L2105S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2105S1O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2120S0O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2120S1O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2120S2O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2120S3O0
namespace FifthStrict.CloudRoute.Crop.P525L2120S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0525Block0008 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0525Block0008 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P525L2120S4O0
