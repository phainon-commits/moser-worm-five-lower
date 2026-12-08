import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P135L55S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,12,1,7,4,8,0,2,0,3,1,1,12,1,0,0] [0],.land 135 55 0 0],[0,1,-9,398995868554933]⟩
def localLedger : Ledger := fun key => if key = (135,55,0,0) then some [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(398995868554933,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P135L55S0O0
namespace FifthStrict.CloudRoute.Crop.P135L55S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,12,1,7,8,0,1,1,0] [0],.land 135 55 1 0],[0,1,-9,298543979586360]⟩
def localLedger : Ledger := fun key => if key = (135,55,1,0) then some [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(298543979586360,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P135L55S1O0
namespace FifthStrict.CloudRoute.Crop.P135L55S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,12,1,7,8,0,1,1,0] [0],.land 135 55 2 0],[0,1,-9,198120913655402]⟩
def localLedger : Ledger := fun key => if key = (135,55,2,0) then some [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(198120913655402,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P135L55S2O0
namespace FifthStrict.CloudRoute.Crop.P135L55S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,2,12,1,7,8,0,1,1,0] [0],.land 135 55 3 0,.corner [1,72057594037927936,6,2,12,1,7,8,0,1,3,0] [0]],[0,1,-9,97273428495560,2,-7,4085122267691468]⟩
def localLedger : Ledger := fun key => if key = (135,55,3,0) then some [(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(0,4085122267691468),(-5439393586742557,0),(97273428495560,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P135L55S3O0
namespace FifthStrict.CloudRoute.Crop.P135L55S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 135 55 5 0,.corner [1,72057594037927936,5,2,12,1,7,8,0] [0]],[0,1,-7,4002572367385678]⟩
def localLedger : Ledger := fun key => if key = (135,55,5,0) then some [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4002572367385678),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P135L55S5O0
namespace FifthStrict.CloudRoute.Crop.P135L55S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 135 55 6 0,.corner [1,72057594037927936,4,2,1,7,8,0] [0]],[0,1,-7,4002572367385678]⟩
def localLedger : Ledger := fun key => if key = (135,55,6,0) then some [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4002572367385678),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P135L55S6O0
namespace FifthStrict.CloudRoute.Crop.P135L270S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [2,53359808838572544,4,0,2,1,7,0,18697785199355392,4,0,2,1,4,0] [0],.corner [1,72057594037927936,8,0,8,2,12,1,3,10,11,2,0,4,1,1,8,1,0,0] [12,0,1,0,0],.corner [1,72057594037927936,5,0,8,2,1,7,0] [0]],[0,1,-1,66026219018932111,0,2,-1,66026219018932111,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P135L270S1O0
namespace FifthStrict.CloudRoute.Crop.P135L270S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,12,1,6,7,10,11,2,0,4,1,1,2,1,0,0] [0],.corner [2,53359808838572544,4,0,2,1,7,0,18697785199355392,4,0,2,1,4,0] [0],.corner [1,72057594037927936,5,0,2,1,6,7,0] [0]],[0,1,2,-1,66026219018932111,-3,212227132560853208]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P135L270S2O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0135Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P135L55S0O0.localLedger,P135L55S0O0.packet,P135L55S0O0.box),(P135L55S1O0.localLedger,P135L55S1O0.packet,P135L55S1O0.box),(P135L55S2O0.localLedger,P135L55S2O0.packet,P135L55S2O0.box),(P135L55S3O0.localLedger,P135L55S3O0.packet,P135L55S3O0.box),(P135L55S5O0.localLedger,P135L55S5O0.packet,P135L55S5O0.box),(P135L55S6O0.localLedger,P135L55S6O0.packet,P135L55S6O0.box),(P135L270S1O0.localLedger,P135L270S1O0.packet,P135L270S1O0.box),(P135L270S2O0.localLedger,P135L270S2O0.packet,P135L270S2O0.box)]
private theorem batchOK_Part0135Block0000 : CropRoute.batchPackets batchRows_Part0135Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P135L55S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L55S0O0
namespace FifthStrict.CloudRoute.Crop.P135L55S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L55S1O0
namespace FifthStrict.CloudRoute.Crop.P135L55S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L55S2O0
namespace FifthStrict.CloudRoute.Crop.P135L55S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L55S3O0
namespace FifthStrict.CloudRoute.Crop.P135L55S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L55S5O0
namespace FifthStrict.CloudRoute.Crop.P135L55S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L55S6O0
namespace FifthStrict.CloudRoute.Crop.P135L270S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L270S1O0
namespace FifthStrict.CloudRoute.Crop.P135L270S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0135Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0135Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P135L270S2O0
